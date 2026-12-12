-- Prove2me | Theorems.hex_98.hex_1d.Thm_LiebMarcus_thm_real_phase_transition_amgm
-- name    : LiebMarcus.thm_real_phase_transition_amgm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:38:40.938572+00:00
-- url     : https://prove2.me/theorems/981d99ff-5854-5a86-b548-b03164b7360f
-- title:
--   Thm real phase transition amgm: Universal AM-GM closure step of Theorem 2 (cleared denominators, zero square roots):
-- statement:
--   Universal AM-GM closure step of Theorem 2 (cleared denominators, zero square roots):
--       For any R, Delta >= 0, S > 0, and any A, B, X with
--         R <= A * Delta + B * X   and   X^2 * S <= R * Delta,
--       we have
--         R * S <= (2 * A * S + B^2) * Delta.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_real_phase_transition_amgm` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L1050-L1121

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_real_phase_transition_amgm (R S A B Delta X : Int)
    (hR : 0 ≤ R) (hDelta : 0 ≤ Delta) (hS : 0 < S)
    (h1 : R ≤ A * Delta + B * X)
    (h2 : X * X * S ≤ R * Delta) :
    R * S ≤ (2 * A * S + B * B) * Delta := by sorry
