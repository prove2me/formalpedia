-- Prove2me | Theorems.hex_9c.hex_09.Thm_TapeMulV2_product_sum_exact_attainment
-- name    : TapeMulV2.product_sum_exact_attainment
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:00:25.194674+00:00
-- url     : https://prove2.me/theorems/9c09b76c-04b7-58a6-bff1-57d6f03ad480
-- title:
--   Product sum exact attainment: Theorem 4.2(b): Exact constructive attainment: k* = floor(s/2), b* = ceil(s/2)
-- statement:
--   Theorem 4.2(b): Exact constructive attainment: k* = floor(s/2), b* = ceil(s/2)
--       with s = ceil(2*sqrt(m)) satisfies k* + b* = s and k* * b* >= m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.product_sum_exact_attainment` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1486-L1535

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.product_sum_exact_attainment (m : Nat) (hm : 1 ≤ m) :
    let s := ceilTwoSqrt m
    let k := s / 2
    let b := s - s / 2
    1 ≤ k ∧ 1 ≤ b ∧ k + b = s ∧ m ≤ k * b := by sorry
