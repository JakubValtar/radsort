use core::{mem::MaybeUninit, slice};

use alloc::{boxed::Box, vec::Vec};

/// Bucket count / offset integer type (`u32` or `usize`).
pub(crate) trait Offset: Copy + Eq + Default {
    const ZERO: Self;
    fn as_usize(self) -> usize;
    fn bitor(self, rhs: Self) -> Self;
    fn wrapping_add(self, rhs: Self) -> Self;
    fn wrapping_add_one(self) -> Self;
    fn wrapping_add_four(self) -> Self;
}

impl Offset for u32 {
    const ZERO: Self = 0;
    #[inline(always)]
    fn as_usize(self) -> usize {
        self as usize
    }
    #[inline(always)]
    fn bitor(self, rhs: Self) -> Self {
        self | rhs
    }
    #[inline(always)]
    fn wrapping_add(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }
    #[inline(always)]
    fn wrapping_add_one(self) -> Self {
        self.wrapping_add(1)
    }
    #[inline(always)]
    fn wrapping_add_four(self) -> Self {
        self.wrapping_add(4)
    }
}

impl Offset for usize {
    const ZERO: Self = 0;
    #[inline(always)]
    fn as_usize(self) -> usize {
        self
    }
    #[inline(always)]
    fn bitor(self, rhs: Self) -> Self {
        self | rhs
    }
    #[inline(always)]
    fn wrapping_add(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }
    #[inline(always)]
    fn wrapping_add_one(self) -> Self {
        self.wrapping_add(1)
    }
    #[inline(always)]
    fn wrapping_add_four(self) -> Self {
        self.wrapping_add(4)
    }
}

/// Double buffer. Wraps a mutable slice and allocates a scratch memory of the same size, so that
/// elements can be freely scattered from buffer to buffer.
///
/// # Drop behavior
///
/// Drop ensures that the mutable slice this buffer was constructed with contains all the original
/// elements.
pub struct DoubleBuffer<'a, T> {
    slice: &'a mut [MaybeUninit<T>],
    scratch: Box<[MaybeUninit<T>]>,
    slice_is_write: bool,
}

impl<'a, T> DoubleBuffer<'a, T> {
    /// Creates a double buffer, allocating a scratch buffer of the same length as the input slice.
    ///
    /// The supplied slice becomes the read buffer, the scratch buffer becomes the write buffer.
    pub fn new(slice: &'a mut [T]) -> Self {
        // SAFETY: The Drop impl ensures that the slice is initialized.
        let slice = unsafe { slice_as_uninit_mut(slice) };
        let scratch = {
            let mut v = Vec::with_capacity(slice.len());
            // SAFETY: we just allocated this capacity and MaybeUninit can be garbage.
            unsafe {
                v.set_len(slice.len());
            }
            v.into_boxed_slice()
        };
        DoubleBuffer {
            slice,
            scratch,
            slice_is_write: false,
        }
    }

    /// Returns the current read and write buffers.
    #[inline(always)]
    pub(crate) fn as_read_write(&mut self) -> (&[T], &mut [MaybeUninit<T>]) {
        let (read, write): (&[MaybeUninit<T>], &mut [MaybeUninit<T>]) = if self.slice_is_write {
            (self.scratch.as_ref(), self.slice)
        } else {
            (self.slice, self.scratch.as_mut())
        };

        // SAFETY: The read buffer is always initialized.
        let read = unsafe { slice_assume_init_ref(read) };

        (read, write)
    }

    /// 4-way unrolled tight scatter loop for uniform / low-skew passes.
    ///
    /// Pre-extracting 4 buckets per iteration exposes load/key ILP across
    /// scatter cache misses without adding register spills or skew branches.
    #[inline(always)]
    pub(crate) fn scatter_direct<const N: usize, O, F>(
        &mut self,
        working_offsets: &mut [O; N],
        mut bucket_fn: F,
    ) where
        O: Offset,
        F: FnMut(&T) -> usize,
    {
        let (read, write) = self.as_read_write();
        let len = write.len();

        let mut chunks = read.chunks_exact(4);
        for chunk in &mut chunks {
            let b0 = bucket_fn(&chunk[0]);
            let b1 = bucket_fn(&chunk[1]);
            let b2 = bucket_fn(&chunk[2]);
            let b3 = bucket_fn(&chunk[3]);

            let buckets = [b0, b1, b2, b3];
            for j in 0..4 {
                let offset = &mut working_offsets[buckets[j]];
                let index = offset.as_usize();
                *offset = offset.wrapping_add_one();
                if index >= len {
                    return;
                }
                unsafe {
                    // SAFETY: `index < len`, pointers are valid/aligned for `T`,
                    // and `read`/`write` belong to disjoint buffers.
                    write
                        .get_unchecked_mut(index)
                        .as_mut_ptr()
                        .copy_from_nonoverlapping(&chunk[j] as *const T, 1);
                }
            }
        }

        for t in chunks.remainder() {
            let b = bucket_fn(t);
            let offset = &mut working_offsets[b];
            let index = offset.as_usize();
            *offset = offset.wrapping_add_one();
            if index >= len {
                return;
            }
            unsafe {
                // SAFETY: `index < len`, pointers are valid/aligned for `T`,
                // and `read`/`write` belong to disjoint buffers.
                write
                    .get_unchecked_mut(index)
                    .as_mut_ptr()
                    .copy_from_nonoverlapping(t as *const T, 1);
            }
        }
    }

    /// 4-wide scatter loop with a contiguous run-of-4 fast path for heavily
    /// skewed passes where consecutive elements frequently share a bucket.
    ///
    /// Kept out-of-line so the uniform `scatter_direct` loop stays small enough
    /// for LLVM to unroll digit passes with constant shifts and stay in L1i.
    #[inline(never)]
    pub(crate) fn scatter_skewed<const N: usize, O, F>(
        &mut self,
        working_offsets: &mut [O; N],
        mut bucket_fn: F,
    ) where
        O: Offset,
        F: FnMut(&T) -> usize,
    {
        let (read, write) = self.as_read_write();
        let len = write.len();

        let mut chunks = read.chunks_exact(4);
        for chunk in &mut chunks {
            let b0 = bucket_fn(&chunk[0]);
            let b1 = bucket_fn(&chunk[1]);
            let b2 = bucket_fn(&chunk[2]);
            let b3 = bucket_fn(&chunk[3]);

            if b0 == b1 && b1 == b2 && b2 == b3 {
                let offset = &mut working_offsets[b0];
                let start = offset.as_usize();
                let end = match start.checked_add(4) {
                    Some(e) if e <= len => e,
                    _ => return,
                };
                *offset = offset.wrapping_add_four();
                let dst = &mut write[start..end];
                unsafe {
                    // SAFETY: `dst` and `chunk` both have length 4, valid alignment
                    // for `T`, and belong to disjoint buffers (`slice` vs `scratch`).
                    (dst.as_mut_ptr() as *mut T).copy_from_nonoverlapping(chunk.as_ptr(), 4);
                }
            } else {
                let buckets = [b0, b1, b2, b3];
                for j in 0..4 {
                    let b = buckets[j];
                    let offset = &mut working_offsets[b];
                    let index = offset.as_usize();
                    *offset = offset.wrapping_add_one();
                    if index >= len {
                        return;
                    }
                    unsafe {
                        // SAFETY: `index < len`, pointers are valid/aligned for `T`,
                        // and `read`/`write` do not overlap.
                        write
                            .get_unchecked_mut(index)
                            .as_mut_ptr()
                            .copy_from_nonoverlapping(&chunk[j] as *const T, 1);
                    }
                }
            }
        }

        for t in chunks.remainder() {
            let b = bucket_fn(t);
            let offset = &mut working_offsets[b];
            let index = offset.as_usize();
            *offset = offset.wrapping_add_one();
            if index >= len {
                return;
            }
            unsafe {
                // SAFETY: `index < len`, pointers are valid/aligned for `T`,
                // and `read`/`write` do not overlap.
                write
                    .get_unchecked_mut(index)
                    .as_mut_ptr()
                    .copy_from_nonoverlapping(t as *const T, 1);
            }
        }
    }

    /// Dispatches to `scatter_skewed` when a single bucket holds at least a
    /// quarter of all elements, otherwise uses `scatter_direct`.
    #[inline(always)]
    pub(crate) fn scatter_adaptive<const N: usize, O, F>(
        &mut self,
        working_offsets: &mut [O; N],
        max_bucket_count: usize,
        bucket_fn: F,
    ) where
        O: Offset,
        F: FnMut(&T) -> usize,
    {
        if max_bucket_count >= (self.slice.len() >> 2) {
            self.scatter_skewed(working_offsets, bucket_fn);
        } else {
            self.scatter_direct(working_offsets, bucket_fn);
        }
    }

    /// Swaps the read and write buffer, committing the write buffer state.
    ///
    /// # Safety
    ///
    /// The caller must ensure that every element of the write buffer was
    /// written to before calling this function.
    pub unsafe fn swap(&mut self) {
        self.slice_is_write = !self.slice_is_write;
    }
}

/// Ensures that the input slice contains all the original elements.
impl<'a, T> Drop for DoubleBuffer<'a, T> {
    fn drop(&mut self) {
        if self.slice_is_write {
            // The input slice is the write buffer, copy the consistent state from the read buffer
            unsafe {
                // SAFETY: `scratch` is the read buffer, it is initialized. The length is the same.
                self.slice
                    .as_mut_ptr()
                    .copy_from_nonoverlapping(self.scratch.as_ptr(), self.slice.len());
            }
            self.slice_is_write = false;
        }
    }
}

/// Get a slice of the initialized items.
///
/// # Safety
///
/// The caller must ensure that all the items are initialized.
#[inline(always)]
pub unsafe fn slice_assume_init_ref<T>(slice: &[MaybeUninit<T>]) -> &[T] {
    // SAFETY: `[MaybeUninit<T>]` and `[T]` have the same layout.
    unsafe { slice::from_raw_parts(slice.as_ptr() as *const T, slice.len()) }
}

/// View the mutable slice of `T` as a slice of `MaybeUnint<T>`.
///
/// # Safety
///
/// The caller must ensure that all the items of the returned slice are
/// initialized before dropping it.
#[inline(always)]
pub unsafe fn slice_as_uninit_mut<T>(slice: &mut [T]) -> &mut [MaybeUninit<T>] {
    // SAFETY: `[MaybeUninit<T>]` and `[T]` have the same layout.
    unsafe { slice::from_raw_parts_mut(slice.as_mut_ptr() as *mut MaybeUninit<T>, slice.len()) }
}
