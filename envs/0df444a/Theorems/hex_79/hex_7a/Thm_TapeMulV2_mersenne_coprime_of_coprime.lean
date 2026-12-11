-- Prove2me | Theorems.hex_79.hex_7a.Thm_TapeMulV2_mersenne_coprime_of_coprime
-- name    : TapeMulV2.mersenne_coprime_of_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:00:00.713356+00:00
-- url     : https://prove2.me/theorems/797aaf55-c1f8-54f0-9e27-180af35fa172
-- title:
--   Mersenne coprime of coprime (ARR-2026-6W84HHWBAA927T02)
-- statement:
--   Formalized theorem `TapeMulV2.mersenne_coprime_of_coprime` from **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1061-L1063

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.mersenne_coprime_of_coprime {a b : Nat} (h : Nat.gcd a b = 1) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 1 := by sorry
