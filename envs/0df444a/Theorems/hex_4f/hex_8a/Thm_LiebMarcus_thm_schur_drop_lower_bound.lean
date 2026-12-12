-- Prove2me | Theorems.hex_4f.hex_8a.Thm_LiebMarcus_thm_schur_drop_lower_bound
-- name    : LiebMarcus.thm_schur_drop_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:37:58.896804+00:00
-- url     : https://prove2.me/theorems/4f8acc3a-12eb-5f7a-b1d3-f36b0ed90135
-- title:
--   Thm schur drop lower bound: Universal Schur-drop lower bound on Fock shells:
-- statement:
--   Universal Schur-drop lower bound on Fock shells:
--       sum_{k=1}^{q} k * k! a_k >= sum_{k=1}^{q} k! a_k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_schur_drop_lower_bound` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L175-L190

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_schur_drop_lower_bound (q : Nat) (a : Nat → Nat) :
    sumRange (fun k => fact (k + 1) * a (k + 1)) q ≤
    sumRange (fun k => (k + 1) * fact (k + 1) * a (k + 1)) q := by sorry
