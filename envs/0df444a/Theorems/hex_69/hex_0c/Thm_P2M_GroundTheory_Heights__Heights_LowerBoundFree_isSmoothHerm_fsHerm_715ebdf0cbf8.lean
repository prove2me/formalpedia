-- Prove2me | Theorems.hex_69.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isSmoothHerm_fsHerm_715ebdf0cbf8
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_isSmoothHerm_fsHerm_715ebdf0cbf8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:53:40.835584+00:00
-- url     : https://prove2.me/theorems/690c2bd4-08d5-4cbe-a7f0-40550edd17f7
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free is Smooth Herm fs Herm 715ebdf0cbf8: P2 M Ground Theory Heights  Heights Lower Bound Free is Smooth Herm fs Herm 715ebdf0cbf8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free is Smooth Herm fs Herm 715ebdf0cbf8 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free is Smooth Herm fs Herm 715ebdf0cbf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L12-L22

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_isSmoothHerm_fsHerm_715ebdf0cbf8 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (a : K → ℤ) :
    IsSmoothHerm (fsHerm ι a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«isSmoothHerm_fsHerm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_isSmoothHerm_fsHerm_715ebdf0cbf8
