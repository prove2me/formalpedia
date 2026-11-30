-- Prove2me | Theorems.hex_a4.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasStrictFDerivAt_eval_poly_a64b64e6ef25
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasStrictFDerivAt_eval_poly_a64b64e6ef25
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:19.102691+00:00
-- url     : https://prove2.me/theorems/a4b88b28-2d2f-524b-9e57-eba185658aee
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free has Strict FDeriv At eval poly a64b64e6ef25: P2 M Ground Theory Heights  Heights Lower Bound Free has Strict FDeriv At eval poly a64b64e6ef25
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free has Strict FDeriv At eval poly a64b64e6ef25 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free has Strict FDeriv At eval poly a64b64e6ef25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PLevelSetLocalInj.lean#L18-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PLevelSetLocalInj.lean#L18-L61

import Mathlib
import Definitions.hex_72.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLevelSetLocalInj
import Definitions.hex_ec.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PLevelSetLocalInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasStrictFDerivAt_eval_poly_a64b64e6ef25 {J : Type} [Fintype J] (p : MvPolynomial J ℂ) (w₀ : J → ℂ) :
    HasStrictFDerivAt (fun w => eval w p) (polyDiff p w₀) w₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«hasStrictFDerivAt_eval_poly» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasStrictFDerivAt_eval_poly_a64b64e6ef25
