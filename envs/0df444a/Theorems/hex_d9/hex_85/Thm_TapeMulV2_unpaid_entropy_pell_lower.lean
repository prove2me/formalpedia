-- Prove2me | Theorems.hex_d9.hex_85.Thm_TapeMulV2_unpaid_entropy_pell_lower
-- name    : TapeMulV2.unpaid_entropy_pell_lower
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:59:31.320804+00:00
-- url     : https://prove2.me/theorems/d985b6c4-2ed5-557c-92ab-d01051eacdfd
-- title:
--   Unpaid entropy pell lower: Theorem 4.1(c): Arbitrarily sharp cleared-integer LOWER sufficiency thresholds
-- statement:
--   Theorem 4.1(c): Arbitrarily sharp cleared-integer LOWER sufficiency thresholds
--       (even j = 2k): P_{2k} * p <= (P_{2k} - Q_{2k}) * q  ==>  2(q - p)^2 > q^2 (for q >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.unpaid_entropy_pell_lower` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1383-L1439

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.unpaid_entropy_pell_lower (k p q : Nat) (hq : 1 ≤ q)
    (hsuff : (pellPair (2 * k)).1 * p ≤ ((pellPair (2 * k)).1 - (pellPair (2 * k)).2) * q) :
    p < q ∧ 2 * (q - p) * (q - p) > q * q := by sorry
