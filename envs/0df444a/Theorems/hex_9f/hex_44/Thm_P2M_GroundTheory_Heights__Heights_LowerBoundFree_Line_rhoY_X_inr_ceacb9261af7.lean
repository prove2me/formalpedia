-- Prove2me | Theorems.hex_9f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inr_ceacb9261af7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inr_ceacb9261af7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:42:12.181795+00:00
-- url     : https://prove2.me/theorems/9f44a585-fccb-4f20-a811-ba6c15b540eb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line rho Y X inr ceacb9261af7: P2 M Ground Theory Heights  Heights Lower Bound Free Line rho Y X inr ceacb9261af7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line rho Y X inr ceacb9261af7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line rho Y X inr ceacb9261af7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L157-L159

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inr_ceacb9261af7 (q : Unit × Fin ((lineData II hII).N - 1)) (m : Fin 2) :
    rhoY II hII (X ⟨Sum.inr q, m⟩) = X m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«rhoY_X_inr» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inr_ceacb9261af7
