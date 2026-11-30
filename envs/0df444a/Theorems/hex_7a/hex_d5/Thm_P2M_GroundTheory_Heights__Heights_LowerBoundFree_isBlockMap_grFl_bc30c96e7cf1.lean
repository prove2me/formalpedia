-- Prove2me | Theorems.hex_7a.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isBlockMap_grFl_bc30c96e7cf1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_isBlockMap_grFl_bc30c96e7cf1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:32:08.263519+00:00
-- url     : https://prove2.me/theorems/7ad53155-31f6-4d49-ba8b-a83f50e8e8a9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free is Block Map gr Fl bc30c96e7cf1: P2 M Ground Theory Heights  Heights Lower Bound Free is Block Map gr Fl bc30c96e7cf1
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free is Block Map gr Fl bc30c96e7cf1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free is Block Map gr Fl bc30c96e7cf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L62-L76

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
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_isBlockMap_grFl_bc30c96e7cf1 (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    IsBlockMap (grFlKappa Ψ N j hj hjN) (grFlV Ψ N j hj hjN) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«isBlockMap_grFl» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_isBlockMap_grFl_bc30c96e7cf1
