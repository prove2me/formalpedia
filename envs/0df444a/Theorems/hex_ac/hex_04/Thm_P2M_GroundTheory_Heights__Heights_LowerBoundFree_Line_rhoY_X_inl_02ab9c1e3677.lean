-- Prove2me | Theorems.hex_ac.hex_04.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inl_02ab9c1e3677
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inl_02ab9c1e3677
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:43:38.899479+00:00
-- url     : https://prove2.me/theorems/ac04d70e-7cc6-4f36-a4ca-f49df8e19668
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line rho Y X inl 02ab9c1e3677: P2 M Ground Theory Heights  Heights Lower Bound Free Line rho Y X inl 02ab9c1e3677
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line rho Y X inl 02ab9c1e3677 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line rho Y X inl 02ab9c1e3677 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L153-L155

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inl_02ab9c1e3677 (t : Fin 2) :
    rhoY II hII (X ⟨Sum.inl (), t⟩) = C (xL t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«rhoY_X_inl» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inl_02ab9c1e3677
