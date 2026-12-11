-- Prove2me | Theorems.hex_9d.hex_a3.Thm_TapeMulV2_gcd_pow2_sub_one_sub
-- name    : TapeMulV2.gcd_pow2_sub_one_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:58:55.718372+00:00
-- url     : https://prove2.me/theorems/9da3ec82-4217-5070-9c9d-7e4e5e0b8473
-- title:
--   Gcd pow2 sub one sub (ARR-2026-6W84HHWBAA927T02)
-- statement:
--   Formalized theorem `TapeMulV2.gcd_pow2_sub_one_sub` from **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1027-L1033

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.gcd_pow2_sub_one_sub (a b : Nat) (h : b ≤ a) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ (a - b) - 1) (2 ^ b - 1) := by sorry
