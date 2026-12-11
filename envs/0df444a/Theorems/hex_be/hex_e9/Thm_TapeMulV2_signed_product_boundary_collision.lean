-- Prove2me | Theorems.hex_be.hex_e9.Thm_TapeMulV2_signed_product_boundary_collision
-- name    : TapeMulV2.signed_product_boundary_collision
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:57:23.800083+00:00
-- url     : https://prove2.me/theorems/bee9f0fd-baec-5646-b198-2eff321c4b9d
-- title:
--   Signed product boundary collision (ARR-2026-6W84HHWBAA927T02)
-- statement:
--   Formalized theorem `TapeMulV2.signed_product_boundary_collision` from **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1005-L1013

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.signed_product_boundary_collision (B : Nat) (hB : 1 ≤ B) :
    let M : Int := (2 * B ^ 2 : Nat)
    ((B : Int) * (B : Int) - (-(B : Int)) * (B : Int)) = M ∧
    (B : Int) * (B : Int) ≠ (-(B : Int)) * (B : Int) := by sorry
