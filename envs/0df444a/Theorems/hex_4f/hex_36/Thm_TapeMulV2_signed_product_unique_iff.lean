-- Prove2me | Theorems.hex_4f.hex_36.Thm_TapeMulV2_signed_product_unique_iff
-- name    : TapeMulV2.signed_product_unique_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:57:17.868501+00:00
-- url     : https://prove2.me/theorems/4f3630d2-10fa-52f8-aa33-2d731267b56e
-- title:
--   Signed product unique iff (ARR-2026-6W84HHWBAA927T02)
-- statement:
--   Formalized theorem `TapeMulV2.signed_product_unique_iff` from **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L980-L1003

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.signed_product_unique_iff (B M : Nat) (a b a' b' : Int)
    (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B)
    (ha' : a'.natAbs ≤ B) (hb' : b'.natAbs ≤ B)
    (hM : 2 * B ^ 2 < M) (hcong : (M : Int) ∣ (a * b - a' * b')) :
    a * b = a' * b' := by sorry
