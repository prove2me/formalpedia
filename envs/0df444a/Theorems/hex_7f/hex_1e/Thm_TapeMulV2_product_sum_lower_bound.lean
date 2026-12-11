-- Prove2me | Theorems.hex_7f.hex_1e.Thm_TapeMulV2_product_sum_lower_bound
-- name    : TapeMulV2.product_sum_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:00:19.562638+00:00
-- url     : https://prove2.me/theorems/7f1e8e2e-25e7-5f00-a26a-36f809a293c6
-- title:
--   Product sum lower bound: Theorem 4.2(a): Universal lower bound: every (k, b) with k*b >= m satisfies k + b >= ceil(2*sqrt(m))
-- statement:
--   Theorem 4.2(a): Universal lower bound: every (k, b) with k*b >= m satisfies k + b >= ceil(2*sqrt(m)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.product_sum_lower_bound` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1472-L1484

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.product_sum_lower_bound (m k b : Nat) (hm : 1 ≤ m) (hkb : m ≤ k * b) :
    ceilTwoSqrt m ≤ k + b := by sorry
