-- Prove2me | Theorems.hex_4d.hex_30.Thm_TapeMulV2_log2_ge_of_pow2_le
-- name    : TapeMulV2.log2_ge_of_pow2_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:58:32.630551+00:00
-- url     : https://prove2.me/theorems/4d30eedd-84f5-57ea-82f5-a7cc302941ab
-- title:
--   Log2 ge of pow2 le: ! Theorem 4.3: TRUE Constructive Non-Asymptotic Theta(n * sqrt(log2 n)) Separation
-- statement:
--   ! Theorem 4.3: TRUE Constructive Non-Asymptotic Theta(n * sqrt(log2 n)) Separation
--       using real Nat.log2 and exact ceilTwoSqrt.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.log2_ge_of_pow2_le` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1564-L1568

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.log2_ge_of_pow2_le (k n : Nat) (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by sorry
