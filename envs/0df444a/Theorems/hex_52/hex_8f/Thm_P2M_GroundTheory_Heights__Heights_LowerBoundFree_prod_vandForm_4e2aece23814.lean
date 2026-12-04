-- Prove2me | Theorems.hex_52.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_prod_vandForm_4e2aece23814
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_prod_vandForm_4e2aece23814
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:53:52.781583+00:00
-- url     : https://prove2.me/theorems/528f0e9c-2ba3-542e-8f81-8ca62ee21c36
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free prod vand Form 4e2aece23814: P2 M Ground Theory Heights  Heights Lower Bound Free prod vand Form 4e2aece23814
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free prod vand Form 4e2aece23814 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free prod vand Form 4e2aece23814 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L165-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L165-L180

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
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_prod_vandForm_4e2aece23814 :
    ∏ i : Fin (vandCount Ψ N j), linForm Ψ N (vandForm Ψ N j ((Fintype.equivFin (VandPair Ψ N j)).symm i)) =
      vandBlocks Ψ N j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«prod_vandForm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_prod_vandForm_4e2aece23814
