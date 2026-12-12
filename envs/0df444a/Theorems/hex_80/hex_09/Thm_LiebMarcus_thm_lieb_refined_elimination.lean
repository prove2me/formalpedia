-- Prove2me | Theorems.hex_80.hex_09.Thm_LiebMarcus_thm_lieb_refined_elimination
-- name    : LiebMarcus.thm_lieb_refined_elimination
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:36:27.772291+00:00
-- url     : https://prove2.me/theorems/80090864-d10d-5003-9c38-96e9e53310b9
-- title:
--   Thm lieb refined elimination: Refined elimination step with exact S_q(u):
-- statement:
--   Refined elimination step with exact S_q(u):
--       If S * Delta >= U * G and Delta + G >= D (with U >= 0),
--       then (S + U) * Delta >= D * U.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_lieb_refined_elimination` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L282-L292

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_lieb_refined_elimination (D U S G Delta : Int)
    (hU : 0 ≤ U) (hB : U * G ≤ S * Delta) (hA : D ≤ Delta + G) :
    D * U ≤ (S + U) * Delta := by sorry
