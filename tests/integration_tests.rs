#[test]
fn sort_bool() {
    let mut actual = [
        true, false, true, true, true, false, true, true, false, false, false,
    ];
    let mut expected = actual;
    radsort::sort(&mut actual);
    expected.sort();
    assert_eq!(actual, expected);
}

#[test]
fn sort_char() {
    #[rustfmt::skip]
    let mut actual = [
        '\u{0}',     '\u{1}',     '\u{F}',     '\u{7F}',    // 1-byte sequence
        '\u{80}',    '\u{81}',    '\u{FF}',    '\u{7FF}',   // 2-byte sequence
        '\u{800}',   '\u{801}',   '\u{FFF}',   '\u{FFFF}',  // 3-byte sequence
        '\u{10000}', '\u{10001}', '\u{FFFFF}', '\u{10FFFF}' // 4-byte sequence
    ];
    actual.reverse();
    let mut expected = actual;
    radsort::sort(&mut actual);
    expected.sort();
    assert_eq!(actual, expected);
}

#[test]
#[allow(clippy::cognitive_complexity)]
fn sort_integer() {
    macro_rules! implement {
        ($($t:ident)*) => ($(
            let mut actual = [
                $t::MIN, $t::MIN+1, $t::MIN / 2,
                $t::MAX, $t::MAX-1, $t::MAX / 2,
                -1i8 as $t, 0, 1,
            ];
            let mut expected = actual.clone();
            expected.sort();
            radsort::sort(&mut actual);
            assert_eq!(actual, expected);
        )*)
    }
    implement! {
        u8 u16 u32 u64 u128 usize
        i8 i16 i32 i64 i128 isize
    }
}

#[test]
fn sort_float() {
    macro_rules! implement {
        ($($t:ident)*) => ($(
            let mut actual = [
                0.0, -0.0, 1.0, -1.0,
                $t::MIN, $t::MAX,
                $t::MIN_POSITIVE, -$t::MIN_POSITIVE,
                $t::EPSILON, -$t::EPSILON,
                $t::INFINITY, $t::NEG_INFINITY,
            ];
            let mut expected = actual.clone();
            expected.sort_by(|a, b| a.partial_cmp(b).unwrap());
            radsort::sort(&mut actual);
            assert_eq!(actual, expected);
        )*)
    }
    implement! { f32 f64 }
}

#[test]
#[allow(clippy::cognitive_complexity)]
fn sort_cached() {
    macro_rules! implement {
        ($($t:ident)*) => ($(
            let mut actual = [
                $t::MIN, $t::MIN+1, $t::MIN / 2,
                $t::MAX, $t::MAX-1, $t::MAX / 2,
                -1i8 as $t, 0, 1,
            ];
            let mut expected = actual.clone();
            expected.sort();
            radsort::sort_by_cached_key(&mut actual, |t| *t);
            assert_eq!(actual, expected);
        )*)
    }
    implement! {
        u8 u16 u32 u64 u128 usize
        i8 i16 i32 i64 i128 isize
    }
}

#[test]
fn sort_struct() {
    #[derive(PartialEq, Debug, Clone)]
    struct Data(u32);
    let source: Vec<_> = (0..512).map(Data).collect();

    {
        // Sorting references
        let mut actual: Vec<&Data> = source.iter().collect();
        let mut expected = actual.clone();
        radsort::sort_by_key(&mut actual, |d| d.0);
        expected.sort_by_key(|d| d.0);
        assert_eq!(actual, expected);
    }

    {
        // Sorting actual values
        let mut actual = source.clone();
        let mut expected = source;
        radsort::sort_by_key(&mut actual, |d| d.0);
        expected.sort_by_key(|d| d.0);
        assert_eq!(actual, expected);
    }
}

/// Test sorting by multiple keys in a tuple.
#[test]
fn sort_compound() {
    let mut actual = Vec::new();

    for a in 0..10 {
        for b in 0..10 {
            for c in 0..10 {
                for d in 0..10 {
                    actual.push([a, b, c, d]);
                }
            }
        }
    }

    actual.reverse();

    let mut expected = actual.clone();

    radsort::sort_by_key(&mut expected, |a| a[0]);
    radsort::sort_by_key(&mut actual, |a| (a[0],));
    assert_eq!(actual, expected);

    radsort::sort_by_key(&mut expected, |a| a[1]);
    radsort::sort_by_key(&mut expected, |a| a[0]);
    radsort::sort_by_key(&mut actual, |a| (a[0], a[1]));
    assert_eq!(actual, expected);

    radsort::sort_by_key(&mut expected, |a| a[2]);
    radsort::sort_by_key(&mut expected, |a| a[1]);
    radsort::sort_by_key(&mut expected, |a| a[0]);
    radsort::sort_by_key(&mut actual, |a| (a[0], a[1], a[2]));
    assert_eq!(actual, expected);

    radsort::sort_by_key(&mut expected, |a| a[3]);
    radsort::sort_by_key(&mut expected, |a| a[2]);
    radsort::sort_by_key(&mut expected, |a| a[1]);
    radsort::sort_by_key(&mut expected, |a| a[0]);
    radsort::sort_by_key(&mut actual, |a| (a[0], a[1], a[2], a[3]));
    assert_eq!(actual, expected);
}

#[test]
fn sort_zst() {
    let mut actual = [(); 10];
    let mut expected = actual;
    expected.sort();
    radsort::sort_by_key(&mut actual, |_| 0);
    assert_eq!(actual, expected);
}

/// Tests that unreliable key function gets detected
#[test]
#[should_panic(
    expected = "The key function is not reliable: when called repeatedly, \
    it returned different keys for the same element."
)]
fn unreliable_key_function() {
    let mut key_fn_call_count = 0;

    let mut data: Vec<u16> = (200..300).collect();

    radsort::sort_by_key(&mut data, |v| {
        key_fn_call_count += 1;
        if key_fn_call_count == 250 {
            !v // flip all the bits, changing the element bucket
        } else {
            *v
        }
    });
}

/// Tests that the slice is left in a consistent state after a panic.
#[test]
fn exception_safety() {
    // Crossing u8::MAX boundary to make sure that values differ in both bytes
    // and a digit won't be skipped.
    let mut actual: Vec<u16> = (200..300).collect();
    let expected = actual.clone();

    actual.reverse();

    let mut wrapper = std::panic::AssertUnwindSafe(actual.as_mut_slice());

    let e = std::panic::catch_unwind(move || {
        let mut key_fn_call_count = 0;
        radsort::sort_by_key(*wrapper, |v| {
            key_fn_call_count += 1;
            if key_fn_call_count == 250 {
                // Second sorting pass, the slice is being written to
                panic!("panic in the key function");
            } else {
                *v
            }
        });
    })
    .expect_err("panic was not thrown");

    assert_eq!(
        *e.downcast::<&'static str>().expect("unexpected error"),
        "panic in the key function"
    );

    actual.sort();
    assert_eq!(expected, actual);
}

struct XorShift64(u64);

impl XorShift64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

/// Verifies that sorting key-value pairs `(key, original_index)` matches
/// `slice::sort_by_key` in both key order and stability (tie order).
fn assert_stable_int<K>(keys: &[K])
where
    K: radsort::Key + Ord + std::fmt::Debug,
{
    let mut actual: Vec<(K, usize)> = keys
        .iter()
        .copied()
        .enumerate()
        .map(|(i, k)| (k, i))
        .collect();
    let mut expected = actual.clone();
    expected.sort_by_key(|&(k, _)| k);
    radsort::sort_by_key(&mut actual, |&(k, _)| k);
    assert_eq!(actual, expected);

    let mut actual_unopt: Vec<(K, usize)> = keys
        .iter()
        .copied()
        .enumerate()
        .map(|(i, k)| (k, i))
        .collect();
    radsort::unopt::sort_by_key(&mut actual_unopt, |&(k, _)| k);
    assert_eq!(actual_unopt, expected);
}

#[test]
fn stability_small_slices_0_to_128() {
    let mut rng = XorShift64::new(0x9e37_79b9_7f4a_7c15);
    for len in 0..=128 {
        let u8_keys: Vec<u8> = (0..len).map(|_| (rng.next_u64() & 0x07) as u8).collect();
        assert_stable_int(&u8_keys);

        let u16_keys: Vec<u16> = (0..len).map(|_| (rng.next_u64() & 0x1F) as u16).collect();
        assert_stable_int(&u16_keys);

        let u32_keys: Vec<u32> = (0..len).map(|_| (rng.next_u64() & 0x0F) as u32).collect();
        assert_stable_int(&u32_keys);

        let u64_keys: Vec<u64> = (0..len).map(|_| rng.next_u64() & 0x0F).collect();
        assert_stable_int(&u64_keys);

        let i32_keys: Vec<i32> = (0..len)
            .map(|_| ((rng.next_u64() & 0x1F) as i32) - 16)
            .collect();
        assert_stable_int(&i32_keys);

        let i64_keys: Vec<i64> = (0..len)
            .map(|_| ((rng.next_u64() & 0x1F) as i64) - 16)
            .collect();
        assert_stable_int(&i64_keys);

        // Tuples with repeated primary and secondary keys
        let tuple_keys: Vec<(i32, u16)> = (0..len)
            .map(|_| {
                let r = rng.next_u64();
                (((r & 0x03) as i32) - 2, ((r >> 4) & 0x03) as u16)
            })
            .collect();
        let mut actual: Vec<((i32, u16), usize)> = tuple_keys
            .iter()
            .copied()
            .enumerate()
            .map(|(i, k)| (k, i))
            .collect();
        let mut expected = actual.clone();
        expected.sort_by_key(|&(k, _)| k);
        radsort::sort_by_key(&mut actual, |&(k, _)| k);
        assert_eq!(actual, expected);
    }
}

fn cmp_f32_radsort(a: f32, b: f32) -> std::cmp::Ordering {
    match a.partial_cmp(&b) {
        Some(std::cmp::Ordering::Equal) => a.is_sign_positive().cmp(&b.is_sign_positive()),
        Some(ord) => ord,
        None => a.to_bits().cmp(&b.to_bits()),
    }
}

fn cmp_f64_radsort(a: f64, b: f64) -> std::cmp::Ordering {
    match a.partial_cmp(&b) {
        Some(std::cmp::Ordering::Equal) => a.is_sign_positive().cmp(&b.is_sign_positive()),
        Some(ord) => ord,
        None => a.to_bits().cmp(&b.to_bits()),
    }
}

#[test]
fn stability_floats_small_and_large() {
    let mut rng = XorShift64::new(0x1234_abcd_5678_ef01);
    let special_f32: [f32; 12] = [
        f32::NEG_INFINITY,
        f32::MIN,
        -100.5,
        -1.0,
        -f32::MIN_POSITIVE,
        -0.0,
        0.0,
        f32::MIN_POSITIVE,
        1.0,
        100.5,
        f32::MAX,
        f32::INFINITY,
    ];
    let special_f64: [f64; 12] = [
        f64::NEG_INFINITY,
        f64::MIN,
        -100.5,
        -1.0,
        -f64::MIN_POSITIVE,
        -0.0,
        0.0,
        f64::MIN_POSITIVE,
        1.0,
        100.5,
        f64::MAX,
        f64::INFINITY,
    ];

    for &len in &[0usize, 1, 17, 32, 64, 65, 500, 10_000, 20_000] {
        // f32 stability across small-slice, 8-bit, and 11-bit paths
        let mut actual32: Vec<(f32, usize)> = (0..len)
            .map(|i| {
                let idx = (rng.next_u64() as usize) % special_f32.len();
                (special_f32[idx], i)
            })
            .collect();
        let mut expected32 = actual32.clone();
        expected32.sort_by(|a, b| cmp_f32_radsort(a.0, b.0));
        radsort::sort_by_key(&mut actual32, |&(k, _)| k);
        for (a, e) in actual32.iter().zip(expected32.iter()) {
            assert_eq!(a.0.to_bits(), e.0.to_bits());
            assert_eq!(a.1, e.1);
        }

        // f64 stability across small-slice, 8-bit, and 11-bit paths
        let mut actual64: Vec<(f64, usize)> = (0..len)
            .map(|i| {
                let idx = (rng.next_u64() as usize) % special_f64.len();
                (special_f64[idx], i)
            })
            .collect();
        let mut expected64 = actual64.clone();
        expected64.sort_by(|a, b| cmp_f64_radsort(a.0, b.0));
        radsort::sort_by_key(&mut actual64, |&(k, _)| k);
        for (a, e) in actual64.iter().zip(expected64.iter()) {
            assert_eq!(a.0.to_bits(), e.0.to_bits());
            assert_eq!(a.1, e.1);
        }
    }
}

#[test]
fn stability_all_equal_and_single_byte_varying() {
    let mut rng = XorShift64::new(0xfeed_face_cafe_babe);

    for &len in &[32usize, 64, 65, 1_000, 10_000, 20_000] {
        // All-equal u32, u64, f64
        let eq32 = vec![0xdead_beefu32; len];
        assert_stable_int(&eq32);

        let eq64 = vec![0x0123_4567_89ab_cdefu64; len];
        assert_stable_int(&eq64);

        let mut eq_f64: Vec<(f64, usize)> = (0..len).map(|i| (42.25f64, i)).collect();
        let expected_f64 = eq_f64.clone();
        radsort::sort_by_key(&mut eq_f64, |&(k, _)| k);
        assert_eq!(eq_f64, expected_f64);

        // Single-byte-varying in every byte position of u32 (0..4)
        for byte_pos in 0..4 {
            let shift = byte_pos * 8;
            let base = 0x55aa_33ccu32 & !(0xFFu32 << shift);
            let keys: Vec<u32> = (0..len)
                .map(|_| base | (((rng.next_u64() & 0xFF) as u32) << shift))
                .collect();
            assert_stable_int(&keys);
        }

        // Single-byte-varying in every byte position of u64 (0..8)
        for byte_pos in 0..8 {
            let shift = byte_pos * 8;
            let base = 0x1122_3344_5566_7788u64 & !(0xFFu64 << shift);
            let keys: Vec<u64> = (0..len)
                .map(|_| base | ((rng.next_u64() & 0xFF) << shift))
                .collect();
            assert_stable_int(&keys);
        }
    }
}

#[test]
fn stability_large_random_skewed_and_thresholds() {
    let mut rng = XorShift64::new(0x0bad_c0de_1337_beef);
    let sizes = [63usize, 64, 65, 1_000, 8_191, 8_192, 16_383, 16_384, 20_000];

    for &len in &sizes {
        // Uniform random u32 with duplicates (top 20 bits masked to 0xFFFFF)
        let u32_rand: Vec<u32> = (0..len).map(|_| rng.next_u64() as u32).collect();
        assert_stable_int(&u32_rand);

        // Skewed u32 (87.5% concentrated in 1 value -> triggers skewed scatter)
        let u32_skew: Vec<u32> = (0..len)
            .map(|_| {
                let r = rng.next_u64();
                if r & 7 == 0 {
                    r as u32
                } else {
                    0x4200_0007
                }
            })
            .collect();
        assert_stable_int(&u32_skew);

        // Uniform random u64 & i64
        let u64_rand: Vec<u64> = (0..len).map(|_| rng.next_u64()).collect();
        assert_stable_int(&u64_rand);

        let i64_rand: Vec<i64> = (0..len).map(|_| rng.next_u64() as i64).collect();
        assert_stable_int(&i64_rand);

        // Heavily skewed u64 (87.5% concentrated in 1 value)
        let u64_skew: Vec<u64> = (0..len)
            .map(|_| {
                let r = rng.next_u64();
                if r & 7 == 0 {
                    r
                } else {
                    0x1122_3344_5566_7700 | (r & 0x03)
                }
            })
            .collect();
        assert_stable_int(&u64_skew);

        // Tuple key (i32, u64) stability at large N
        let mut tuple_pairs: Vec<((i32, u64), usize)> = (0..len)
            .map(|i| {
                let r = rng.next_u64();
                ((((r & 0x0F) as i32) - 8, (r >> 4) & 0x1F), i)
            })
            .collect();
        let mut expected_tuples = tuple_pairs.clone();
        expected_tuples.sort_by_key(|&(k, _)| k);
        radsort::sort_by_key(&mut tuple_pairs, |&(k, _)| k);
        assert_eq!(tuple_pairs, expected_tuples);
    }
}

#[test]
fn non_copy_drop_types_small_and_large() {
    let mut rng = XorShift64::new(0x5555_aaaa_3333_cccc);
    for &len in &[16usize, 64, 65, 10_000, 20_000] {
        let mut actual: Vec<(u32, String)> = (0..len)
            .map(|i| ((rng.next_u64() & 0x3F) as u32, format!("item-{i}")))
            .collect();
        let mut expected = actual.clone();
        expected.sort_by_key(|(k, _)| *k);
        radsort::sort_by_key(&mut actual, |(k, _)| *k);
        assert_eq!(actual, expected);
    }
}

#[test]
#[should_panic(
    expected = "The key function is not reliable: when called repeatedly, \
    it returned different keys for the same element."
)]
fn unreliable_key_function_wide_radix_u32() {
    let mut calls = 0usize;
    let mut data: Vec<u32> = (0..10_000u32).rev().collect();
    radsort::sort_by_key(&mut data, |v| {
        calls += 1;
        if calls == 15_000 {
            !v
        } else {
            *v
        }
    });
}

#[test]
#[should_panic(
    expected = "The key function is not reliable: when called repeatedly, \
    it returned different keys for the same element."
)]
fn unreliable_key_function_wide_radix_u64() {
    let mut calls = 0usize;
    let mut data: Vec<u64> = (0..20_000u64).rev().collect();
    radsort::sort_by_key(&mut data, |v| {
        calls += 1;
        if calls == 30_000 {
            !v
        } else {
            *v
        }
    });
}
