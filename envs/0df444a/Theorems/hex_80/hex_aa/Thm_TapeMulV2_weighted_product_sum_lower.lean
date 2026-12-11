-- Prove2me | Theorems.hex_80.hex_aa.Thm_TapeMulV2_weighted_product_sum_lower
-- name    : TapeMulV2.weighted_product_sum_lower
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:59:37.226502+00:00
-- url     : https://prove2.me/theorems/80aad194-065a-5ee0-8343-f82b3bfee719
-- title:
--   Weighted product sum lower: Theorem 4.2(c): Weighted tape-tradeoff lower bound (beta*k + alpha*b)^2 >= 4*alpha*beta*m
-- statement:
--   Theorem 4.2(c): Weighted tape-tradeoff lower bound (beta*k + alpha*b)^2 >= 4*alpha*beta*m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.weighted_product_sum_lower` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1537-L1550

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.weighted_product_sum_lower (α β m k b : Nat) (hkb : m ≤ k * b) :
    4 * α * β * m ≤ (β * k + α * b) * (β * k + α * b) := by sorry
