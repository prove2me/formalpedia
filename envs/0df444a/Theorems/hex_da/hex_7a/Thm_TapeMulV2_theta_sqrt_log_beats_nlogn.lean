-- Prove2me | Theorems.hex_da.hex_7a.Thm_TapeMulV2_theta_sqrt_log_beats_nlogn
-- name    : TapeMulV2.theta_sqrt_log_beats_nlogn
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:00:37.574729+00:00
-- url     : https://prove2.me/theorems/da7a5202-57b9-59fb-81d8-4a4316b78e23
-- title:
--   Theta sqrt log beats nlogn: Theorem 4.3(b): True sub-n-log-n separation: for EVERY constant C >= 1 and EVERY
-- statement:
--   Theorem 4.3(b): True sub-n-log-n separation: for EVERY constant C >= 1 and EVERY
--       n >= 2^((2*C + 2)^2),  C * n * ceil(2*sqrt(floor(log2 n))) < n * floor(log2 n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.theta_sqrt_log_beats_nlogn` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1588-L1658

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.theta_sqrt_log_beats_nlogn (C n : Nat) (hC : 1 ≤ C)
    (hn : 2 ^ ((2 * C + 2) * (2 * C + 2)) ≤ n) :
    C * (n * ceilTwoSqrt (Nat.log2 n)) < n * Nat.log2 n := by sorry
