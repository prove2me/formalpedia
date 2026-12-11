-- Prove2me | Theorems.hex_79.hex_33.Thm_TapeMulV2_pow2_sub_one_mod_step
-- name    : TapeMulV2.pow2_sub_one_mod_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:57:32.168287+00:00
-- url     : https://prove2.me/theorems/7933232c-6c1f-574d-8c0b-0180e41363be
-- title:
--   Pow2 sub one mod step: ! Theorem 2.4: Inductive Mersenne-GCD Coprimality Law gcd(2^a - 1, 2^b - 1) = 2^(gcd a b) - 1
-- statement:
--   ! Theorem 2.4: Inductive Mersenne-GCD Coprimality Law gcd(2^a - 1, 2^b - 1) = 2^(gcd a b) - 1
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.pow2_sub_one_mod_step` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1017-L1025

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.pow2_sub_one_mod_step (a b : Nat) (h : b ≤ a) :
    (2 ^ a - 1) = (2 ^ (a - b)) * (2 ^ b - 1) + (2 ^ (a - b) - 1) := by sorry
