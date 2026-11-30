-- Prove2me | Theorems.hex_d8.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ParamImageNull_differentiableAt_segre_comp_e2da49a958ce
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ParamImageNull_differentiableAt_segre_comp_e2da49a958ce
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:38:28.013551+00:00
-- url     : https://prove2.me/theorems/d8bc0466-5152-508c-b143-70cdff291f2c
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Param Image Null differentiable At segre comp e2da49a958ce: P2 M Ground Theory Heights  Heights Lower Bound Free Param Image Null differentiable At
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Param Image Null differentiable At segre comp e2da49a958ce construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Param Image Null differentiable At segre comp e2da49a958ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PParamImageNull.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PParamImageNull.lean#L16-L22

import Mathlib
import Definitions.hex_db.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsParamImageNull
import Definitions.hex_a6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PParamImageNull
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ParamImageNull_differentiableAt_segre_comp_e2da49a958ce {K : Type} [Fintype K] {ι : K → Type} {d : ℕ}
    {f : (Fin d → ℂ) → (Σ k, ι k) → ℂ} {w : Fin d → ℂ} (hf : DifferentiableAt ℂ f w) :
    DifferentiableAt ℂ (fun u => segre (f u)) w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ParamImageNull».«differentiableAt_segre_comp» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ParamImageNull_differentiableAt_segre_comp_e2da49a958ce
