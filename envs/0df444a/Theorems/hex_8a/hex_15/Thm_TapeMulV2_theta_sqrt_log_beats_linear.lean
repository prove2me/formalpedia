-- Prove2me | Theorems.hex_8a.hex_15.Thm_TapeMulV2_theta_sqrt_log_beats_linear
-- name    : TapeMulV2.theta_sqrt_log_beats_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:00:31.244373+00:00
-- url     : https://prove2.me/theorems/8a153f07-2234-5453-9003-31cd7aba8528
-- title:
--   Theta sqrt log beats linear: Theorem 4.3(a): True superlinear separation: for EVERY constant C >= 1 and EVERY
-- statement:
--   Theorem 4.3(a): True superlinear separation: for EVERY constant C >= 1 and EVERY
--       n >= 2^(C^2 + 1),  C * n < n * ceil(2*sqrt(floor(log2 n))).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.theta_sqrt_log_beats_linear` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1570-L1586

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.theta_sqrt_log_beats_linear (C n : Nat) (_hC : 1 ≤ C) (hn : 2 ^ (C * C + 1) ≤ n) :
    C * n < n * ceilTwoSqrt (Nat.log2 n) := by sorry
