-- Prove2me | Theorems.hex_b3.hex_33.Thm_LiebMarcus_thm_weighted_sum_le
-- name    : LiebMarcus.thm_weighted_sum_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:38:10.456773+00:00
-- url     : https://prove2.me/theorems/b333330b-9026-5512-859e-a75e3749dc20
-- title:
--   Thm weighted sum le: Weighted sum dominated by unweighted sum when weights <= M
-- statement:
--   Weighted sum dominated by unweighted sum when weights <= M.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_weighted_sum_le` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L294-L304

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_weighted_sum_le (q M : Nat) (w t : Nat → Nat)
    (hw : ∀ k, k < q → w k ≤ M) :
    sumRange (fun k => w k * t k) q ≤ M * sumRange t q := by sorry
