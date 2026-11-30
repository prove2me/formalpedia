-- Prove2me | Theorems.hex_a7.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_apply_d941f5dfccd6
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_apply_d941f5dfccd6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:46:44.099007+00:00
-- url     : https://prove2.me/theorems/a76e261c-d8cd-576a-ac6a-838b4f407f30
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free poly Diff apply d941f5dfccd6: P2 M Ground Theory Heights  Heights Lower Bound Free poly Diff apply d941f5dfccd6
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free poly Diff apply d941f5dfccd6 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free poly Diff apply d941f5dfccd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PLevelSetLocalInj.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PLevelSetLocalInj.lean#L14-L16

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_apply_d941f5dfccd6 {J : Type} [Fintype J] (p : MvPolynomial J ℂ) (w₀ v : J → ℂ) :
    polyDiff p w₀ v = ∑ j, eval w₀ (pderiv j p) * v j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«polyDiff_apply» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_apply_d941f5dfccd6
