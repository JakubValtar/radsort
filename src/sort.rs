//! Implementations of radix keys and sorting functions.

use core::mem;

use crate::{
    double_buffer::{DoubleBuffer, Offset},
    Key,
};

/// Slices up to this length use a zero-allocation stack-keyed stable binary
/// insertion sort instead of allocating a scratch buffer and zeroing radix
/// histogram tables (unless `unopt` is requested).
const SMALL_SLICE_THRESHOLD: usize = 64;

/// Minimum slice length for 11-bit radix passes on 32-bit and 64-bit keys.
#[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
const WIDE_RADIX_THRESHOLD_U32: usize = 8_192;
#[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
const WIDE_RADIX_THRESHOLD_U64: usize = 16_384;

/// Stable, zero-allocation branchless binary insertion sort with keys cached on
/// the stack.
///
/// Evaluates `key_fn` exactly once per element before mutating `input`, so a
/// panic in `key_fn` leaves `input` untouched.
#[inline]
fn small_slice_sort<T, K, F>(input: &mut [T], mut key_fn: F)
where
    K: Copy + Ord + Default,
    F: FnMut(&T) -> K,
{
    let len = input.len();
    debug_assert!(len <= SMALL_SLICE_THRESHOLD);

    let mut keys = [K::default(); SMALL_SLICE_THRESHOLD];
    for (dst, item) in keys[..len].iter_mut().zip(input.iter()) {
        *dst = key_fn(item);
    }

    for i in 1..len {
        let key = keys[i];
        if keys[i - 1] <= key {
            continue;
        }
        // Branchless upper bound on sorted `keys[..i]`: finds the first index
        // `pos` where `keys[pos] > key`, keeping equal keys in input order.
        let mut base = 0usize;
        let mut size = i;
        while size > 1 {
            let half = size / 2;
            let mid = base + half;
            if keys[mid] <= key {
                base = mid;
            }
            size -= half;
        }
        let pos = base + usize::from(keys[base] <= key);

        keys.copy_within(pos..i, pos + 1);
        keys[pos] = key;
        let ptr = input.as_mut_ptr();
        unsafe {
            // SAFETY: `pos < i < len`, `ptr` has valid mutable provenance for
            // the whole slice, and no operation below can panic.
            let tmp = ptr.add(i).read();
            ptr.add(pos + 1).copy_from(ptr.add(pos), i - pos);
            ptr.add(pos).write(tmp);
        }
    }
}

/// Unsigned integers used as sorting keys for radix sort.
///
/// These keys can be sorted bitwise. For conversion from scalar types, see
/// [`Scalar::to_radix_key()`].
///
/// [`Scalar::to_radix_key()`]: ../scalar/trait.Scalar.html#tymethod.to_radix_key
pub trait RadixKey: Key + Ord + Default {
    /// Sorts the slice using provided key extraction function.
    /// Runs one of the other functions, based on the length of the slice.
    #[inline]
    fn radix_sort<T, F>(slice: &mut [T], mut key_fn: F, unopt: bool)
    where
        F: FnMut(&T) -> Self,
    {
        // Sorting has no meaningful behavior on zero-sized types.
        if mem::size_of::<T>() == 0 {
            return;
        }

        let len = slice.len();
        if len < 2 {
            return;
        }

        if !unopt && len <= SMALL_SLICE_THRESHOLD {
            small_slice_sort(slice, |t| key_fn(t));
            return;
        }

        #[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
        {
            if len <= u32::MAX as usize {
                Self::radix_sort_u32(slice, |t| key_fn(t), unopt);
                return;
            }
        }

        Self::radix_sort_usize(slice, |t| key_fn(t), unopt);
    }

    /// Sorting for slices with up to `u32::MAX` elements, which is a majority
    /// of cases. Uses `u32` indices for histograms and offsets to save cache
    /// space.
    #[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
    fn radix_sort_u32<T, F>(slice: &mut [T], key_fn: F, unopt: bool)
    where
        F: FnMut(&T) -> Self;

    /// Sorting function for slices with up to `usize::MAX` elements.
    fn radix_sort_usize<T, F>(slice: &mut [T], key_fn: F, unopt: bool)
    where
        F: FnMut(&T) -> Self;
}

/// Computes exclusive prefix sum in-place over `buckets` and returns the
/// bitwise OR of all bucket counts (used to detect heavily skewed passes
/// without adding a serial compare/cmov chain to the prefix sum).
#[inline(always)]
fn prefix_sum<O: Offset>(buckets: &mut [O]) -> usize {
    let mut acc = O::ZERO;
    let mut or_counts = O::ZERO;
    for count in buckets.iter_mut() {
        let c = *count;
        or_counts = or_counts.bitor(c);
        *count = acc;
        acc = acc.wrapping_add(c);
    }
    or_counts.as_usize()
}

/// Verifies that every bucket received its exact expected count after scatter.
#[inline(always)]
fn verify_bucket_sizes<O: Offset>(init: &[O], working: &[O], len: O) -> bool {
    let n = init.len();
    working[..n - 1] == init[1..n] && working[n - 1] == len
}

/// 3-pass (11 + 11 + 10 bits) radix sort for 32-bit keys using `u32` offsets.
#[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
#[inline(never)]
fn radix_sort_u32_11bit<T, F>(input: &mut [T], mut key_fn: F)
where
    F: FnMut(&T) -> u32,
{
    const B0: usize = 1 << 11;
    const B1: usize = 1 << 11;
    const B2: usize = 1 << 10;
    // Pad each histogram by 16 u32s (64 B = 1 cache line) so tables land on
    // distinct 4 KiB-aliased cache-line offsets instead of aliasing at 0x000.
    const P0: usize = B0 + 16;
    const P1: usize = B1 + 16;
    const M11: u32 = (1 << 11) - 1;

    let len = input.len();
    let len_u32 = len as u32;

    let mut h0 = [0u32; P0];
    let mut h1 = [0u32; P1];
    let mut h2 = [0u32; B2];
    let mut last_key = 0u32;

    let mut chunks = input.chunks_exact(4);
    for chunk in &mut chunks {
        let k0 = key_fn(&chunk[0]);
        let k1 = key_fn(&chunk[1]);
        if k0 == k1 {
            let k2 = key_fn(&chunk[2]);
            let k3 = key_fn(&chunk[3]);
            last_key = k3;
            if k1 == k2 && k2 == k3 {
                h0[(k0 & M11) as usize] += 4;
                h1[((k0 >> 11) & M11) as usize] += 4;
                h2[(k0 >> 22) as usize] += 4;
                continue;
            }
            for k in [k0, k1, k2, k3] {
                h0[(k & M11) as usize] += 1;
                h1[((k >> 11) & M11) as usize] += 1;
                h2[(k >> 22) as usize] += 1;
            }
        } else {
            h0[(k0 & M11) as usize] += 1;
            h1[((k0 >> 11) & M11) as usize] += 1;
            h2[(k0 >> 22) as usize] += 1;
            h0[(k1 & M11) as usize] += 1;
            h1[((k1 >> 11) & M11) as usize] += 1;
            h2[(k1 >> 22) as usize] += 1;
            let k2 = key_fn(&chunk[2]);
            h0[(k2 & M11) as usize] += 1;
            h1[((k2 >> 11) & M11) as usize] += 1;
            h2[(k2 >> 22) as usize] += 1;
            let k3 = key_fn(&chunk[3]);
            last_key = k3;
            h0[(k3 & M11) as usize] += 1;
            h1[((k3 >> 11) & M11) as usize] += 1;
            h2[(k3 >> 22) as usize] += 1;
        }
    }
    for t in chunks.remainder() {
        let k = key_fn(t);
        last_key = k;
        h0[(k & M11) as usize] += 1;
        h1[((k >> 11) & M11) as usize] += 1;
        h2[(k >> 22) as usize] += 1;
    }

    let skip0 = h0[(last_key & M11) as usize] == len_u32;
    let skip1 = h1[((last_key >> 11) & M11) as usize] == len_u32;
    let skip2 = h2[(last_key >> 22) as usize] == len_u32;

    if skip0 && skip1 && skip2 {
        return;
    }

    let mut buffer = DoubleBuffer::new(input);

    macro_rules! run_pass {
        ($skip:expr, $hist:expr, $buckets:expr, $extract:expr) => {
            if !$skip {
                let init = &mut $hist[..$buckets];
                let max_count = prefix_sum(init);
                let mut working = [0u32; $buckets];
                working.copy_from_slice(init);
                buffer.scatter_adaptive(&mut working, max_count, $extract);
                if !verify_bucket_sizes(init, &working, len_u32) {
                    drop(buffer);
                    panic!(
                        "The key function is not reliable: when called repeatedly, \
                        it returned different keys for the same element."
                    );
                }
                unsafe {
                    // SAFETY: every index was written to.
                    buffer.swap();
                }
            }
        };
    }

    run_pass!(skip0, h0, B0, |t| (key_fn(t) & M11) as usize);
    run_pass!(skip1, h1, B1, |t| ((key_fn(t) >> 11) & M11) as usize);
    run_pass!(skip2, h2, B2, |t| (key_fn(t) >> 22) as usize);

    drop(buffer);
}

/// 6-pass (11 + 11 + 11 + 11 + 10 + 10 bits) radix sort for 64-bit keys using `u32` offsets.
#[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
#[inline(never)]
fn radix_sort_u64_11bit<T, F>(input: &mut [T], mut key_fn: F)
where
    F: FnMut(&T) -> u64,
{
    const B11: usize = 1 << 11;
    const B10: usize = 1 << 10;
    const P11: usize = B11 + 16;
    const P10: usize = B10 + 16;
    const M11: u64 = (1 << 11) - 1;
    const M10: u64 = (1 << 10) - 1;

    let len = input.len();
    let len_u32 = len as u32;

    let mut h0 = [0u32; P11];
    let mut h1 = [0u32; P11];
    let mut h2 = [0u32; P11];
    let mut h3 = [0u32; P11];
    let mut h4 = [0u32; P10];
    let mut h5 = [0u32; B10];
    let mut last_key = 0u64;

    let mut chunks = input.chunks_exact(4);
    for chunk in &mut chunks {
        let k0 = key_fn(&chunk[0]);
        let k1 = key_fn(&chunk[1]);
        if k0 == k1 {
            let k2 = key_fn(&chunk[2]);
            let k3 = key_fn(&chunk[3]);
            last_key = k3;
            if k1 == k2 && k2 == k3 {
                h0[(k0 & M11) as usize] += 4;
                h1[((k0 >> 11) & M11) as usize] += 4;
                h2[((k0 >> 22) & M11) as usize] += 4;
                h3[((k0 >> 33) & M11) as usize] += 4;
                h4[((k0 >> 44) & M10) as usize] += 4;
                h5[(k0 >> 54) as usize] += 4;
                continue;
            }
            for k in [k0, k1, k2, k3] {
                h0[(k & M11) as usize] += 1;
                h1[((k >> 11) & M11) as usize] += 1;
                h2[((k >> 22) & M11) as usize] += 1;
                h3[((k >> 33) & M11) as usize] += 1;
                h4[((k >> 44) & M10) as usize] += 1;
                h5[(k >> 54) as usize] += 1;
            }
        } else {
            h0[(k0 & M11) as usize] += 1;
            h1[((k0 >> 11) & M11) as usize] += 1;
            h2[((k0 >> 22) & M11) as usize] += 1;
            h3[((k0 >> 33) & M11) as usize] += 1;
            h4[((k0 >> 44) & M10) as usize] += 1;
            h5[(k0 >> 54) as usize] += 1;
            h0[(k1 & M11) as usize] += 1;
            h1[((k1 >> 11) & M11) as usize] += 1;
            h2[((k1 >> 22) & M11) as usize] += 1;
            h3[((k1 >> 33) & M11) as usize] += 1;
            h4[((k1 >> 44) & M10) as usize] += 1;
            h5[(k1 >> 54) as usize] += 1;
            let k2 = key_fn(&chunk[2]);
            h0[(k2 & M11) as usize] += 1;
            h1[((k2 >> 11) & M11) as usize] += 1;
            h2[((k2 >> 22) & M11) as usize] += 1;
            h3[((k2 >> 33) & M11) as usize] += 1;
            h4[((k2 >> 44) & M10) as usize] += 1;
            h5[(k2 >> 54) as usize] += 1;
            let k3 = key_fn(&chunk[3]);
            last_key = k3;
            h0[(k3 & M11) as usize] += 1;
            h1[((k3 >> 11) & M11) as usize] += 1;
            h2[((k3 >> 22) & M11) as usize] += 1;
            h3[((k3 >> 33) & M11) as usize] += 1;
            h4[((k3 >> 44) & M10) as usize] += 1;
            h5[(k3 >> 54) as usize] += 1;
        }
    }
    for t in chunks.remainder() {
        let k = key_fn(t);
        last_key = k;
        h0[(k & M11) as usize] += 1;
        h1[((k >> 11) & M11) as usize] += 1;
        h2[((k >> 22) & M11) as usize] += 1;
        h3[((k >> 33) & M11) as usize] += 1;
        h4[((k >> 44) & M10) as usize] += 1;
        h5[(k >> 54) as usize] += 1;
    }

    let skip0 = h0[(last_key & M11) as usize] == len_u32;
    let skip1 = h1[((last_key >> 11) & M11) as usize] == len_u32;
    let skip2 = h2[((last_key >> 22) & M11) as usize] == len_u32;
    let skip3 = h3[((last_key >> 33) & M11) as usize] == len_u32;
    let skip4 = h4[((last_key >> 44) & M10) as usize] == len_u32;
    let skip5 = h5[(last_key >> 54) as usize] == len_u32;

    if skip0 && skip1 && skip2 && skip3 && skip4 && skip5 {
        return;
    }

    let mut buffer = DoubleBuffer::new(input);

    macro_rules! run_pass {
        ($skip:expr, $hist:expr, $buckets:expr, $extract:expr) => {
            if !$skip {
                let init = &mut $hist[..$buckets];
                let max_count = prefix_sum(init);
                let mut working = [0u32; $buckets];
                working.copy_from_slice(init);
                buffer.scatter_adaptive(&mut working, max_count, $extract);
                if !verify_bucket_sizes(init, &working, len_u32) {
                    drop(buffer);
                    panic!(
                        "The key function is not reliable: when called repeatedly, \
                        it returned different keys for the same element."
                    );
                }
                unsafe {
                    // SAFETY: every index was written to.
                    buffer.swap();
                }
            }
        };
    }

    run_pass!(skip0, h0, B11, |t| (key_fn(t) & M11) as usize);
    run_pass!(skip1, h1, B11, |t| ((key_fn(t) >> 11) & M11) as usize);
    run_pass!(skip2, h2, B11, |t| ((key_fn(t) >> 22) & M11) as usize);
    run_pass!(skip3, h3, B11, |t| ((key_fn(t) >> 33) & M11) as usize);
    run_pass!(skip4, h4, B10, |t| ((key_fn(t) >> 44) & M10) as usize);
    run_pass!(skip5, h5, B10, |t| (key_fn(t) >> 54) as usize);

    drop(buffer);
}

macro_rules! sort_impl {
    ($name:ident, $radix_key_type:ty, $offset_type:ty, [$($d:literal),+]) => {
        #[inline(never)] // Don't inline, the offset array needs a lot of stack
        fn $name<T, F>(input: &mut [T], mut key_fn: F, unopt: bool)
        where
            F: FnMut(&T) -> $radix_key_type,
        {
            // This implementation is radix 256, so the size of a digit is 8 bits / one byte.
            const DIGIT_BITS: usize = 8;

            const RADIX_KEY_BITS: usize = mem::size_of::<$radix_key_type>() * 8;

            // Have one bucket for each possible value of the digit
            const BUCKET_COUNT: usize = 1 << DIGIT_BITS;

            const DIGIT_COUNT: usize = (RADIX_KEY_BITS + DIGIT_BITS - 1) / DIGIT_BITS;

            let digit_skip_enabled: bool = !unopt;
            let len = input.len();
            let len_offset = len as $offset_type;

            /// Extracts the digit from the key, starting with the least significant digit.
            /// The digit is used as a bucket index.
            #[inline(always)]
            fn extract_digit(key: $radix_key_type, digit: usize) -> usize {
                const DIGIT_MASK: $radix_key_type = ((1 << DIGIT_BITS) - 1) as $radix_key_type;
                ((key >> (digit * DIGIT_BITS)) & DIGIT_MASK) as usize
            }

            // In the worst case (`u128` key, `input.len() >= u32::MAX`) uses 32 KiB on the stack.
            let mut offsets = [[0 as $offset_type; BUCKET_COUNT]; DIGIT_COUNT];
            let mut max_counts = [0usize; DIGIT_COUNT];
            let mut skip_digit = [false; DIGIT_COUNT];
            let mut active_digits: usize = 0;

            {
                let mut last_key: $radix_key_type = 0;
                let mut chunks = input.chunks_exact(4);
                for chunk in &mut chunks {
                    let k0 = key_fn(&chunk[0]);
                    let k1 = key_fn(&chunk[1]);
                    if k0 == k1 {
                        let k2 = key_fn(&chunk[2]);
                        let k3 = key_fn(&chunk[3]);
                        last_key = k3;
                        if k1 == k2 && k2 == k3 {
                            for digit in 0..DIGIT_COUNT {
                                offsets[digit][extract_digit(k0, digit)] += 4;
                            }
                            continue;
                        }
                        for k in [k0, k1, k2, k3] {
                            for digit in 0..DIGIT_COUNT {
                                offsets[digit][extract_digit(k, digit)] += 1;
                            }
                        }
                    } else {
                        for digit in 0..DIGIT_COUNT {
                            offsets[digit][extract_digit(k0, digit)] += 1;
                        }
                        for digit in 0..DIGIT_COUNT {
                            offsets[digit][extract_digit(k1, digit)] += 1;
                        }
                        let k2 = key_fn(&chunk[2]);
                        for digit in 0..DIGIT_COUNT {
                            offsets[digit][extract_digit(k2, digit)] += 1;
                        }
                        let k3 = key_fn(&chunk[3]);
                        last_key = k3;
                        for digit in 0..DIGIT_COUNT {
                            offsets[digit][extract_digit(k3, digit)] += 1;
                        }
                    }
                }
                for t in chunks.remainder() {
                    let key = key_fn(t);
                    last_key = key;
                    for digit in 0..DIGIT_COUNT {
                        offsets[digit][extract_digit(key, digit)] += 1;
                    }
                }

                for digit in 0..DIGIT_COUNT {
                    if digit_skip_enabled {
                        let last_bucket = extract_digit(last_key, digit);
                        if offsets[digit][last_bucket] == len_offset {
                            skip_digit[digit] = true;
                            continue;
                        }
                    }
                    active_digits += 1;
                    max_counts[digit] = prefix_sum(&mut offsets[digit]);
                }
            }

            // If all digits are uniform, the slice is already sorted; skip
            // scratch allocation entirely.
            if active_digits == 0 {
                return;
            }

            // Drop impl of DoubleBuffer ensures that `input` is consistent,
            // e.g. in case of panic in the key function.
            let mut buffer = DoubleBuffer::new(input);

            // Unrolled compile-time constant digit shifts eliminate variable
            // shifts (`shr %cl`) and enable single-instruction byte extraction.
            $(
                if !(digit_skip_enabled && skip_digit[$d]) {
                    let init_offsets = &offsets[$d];
                    let mut working_offsets = *init_offsets;

                    buffer.scatter_adaptive(&mut working_offsets, max_counts[$d], |t| {
                        extract_digit(key_fn(t), $d)
                    });

                    if !verify_bucket_sizes(&offsets[$d], &working_offsets, len_offset) {
                        drop(buffer);
                        panic!(
                            "The key function is not reliable: when called repeatedly, \
                            it returned different keys for the same element."
                        )
                    }

                    unsafe {
                        // SAFETY: we just ensured that every index was written to.
                        buffer.swap();
                    }
                }
            )+

            // The Drop impl will copy the last completed buffer into the slice.
            drop(buffer);
        }
    };
}

impl RadixKey for u8 {
    #[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
    sort_impl!(radix_sort_u32, u8, u32, [0]);
    sort_impl!(radix_sort_usize, u8, usize, [0]);
}

impl RadixKey for u16 {
    #[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
    sort_impl!(radix_sort_u32, u16, u32, [0, 1]);
    sort_impl!(radix_sort_usize, u16, usize, [0, 1]);
}

impl RadixKey for u32 {
    #[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
    #[inline]
    fn radix_sort_u32<T, F>(slice: &mut [T], key_fn: F, unopt: bool)
    where
        F: FnMut(&T) -> Self,
    {
        if !unopt && slice.len() >= WIDE_RADIX_THRESHOLD_U32 {
            radix_sort_u32_11bit(slice, key_fn);
        } else {
            radix_sort_u32_8bit(slice, key_fn, unopt);
        }
    }

    sort_impl!(radix_sort_usize, u32, usize, [0, 1, 2, 3]);
}

#[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
sort_impl!(radix_sort_u32_8bit, u32, u32, [0, 1, 2, 3]);

impl RadixKey for u64 {
    #[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
    #[inline]
    fn radix_sort_u32<T, F>(slice: &mut [T], key_fn: F, unopt: bool)
    where
        F: FnMut(&T) -> Self,
    {
        if !unopt && slice.len() >= WIDE_RADIX_THRESHOLD_U64 {
            radix_sort_u64_11bit(slice, key_fn);
        } else {
            radix_sort_u64_8bit(slice, key_fn, unopt);
        }
    }

    sort_impl!(radix_sort_usize, u64, usize, [0, 1, 2, 3, 4, 5, 6, 7]);
}

#[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
sort_impl!(radix_sort_u64_8bit, u64, u32, [0, 1, 2, 3, 4, 5, 6, 7]);

impl RadixKey for u128 {
    #[cfg(not(any(target_pointer_width = "16", target_pointer_width = "32")))]
    sort_impl!(
        radix_sort_u32,
        u128,
        u32,
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    );
    sort_impl!(
        radix_sort_usize,
        u128,
        usize,
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    );
}
