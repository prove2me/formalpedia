-- Prove2me | Theorems.hex_b6.hex_12.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_vandForm_3c28475cdf20
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_vandForm_3c28475cdf20
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:53:04.891707+00:00
-- url     : https://prove2.me/theorems/b612149b-a898-4368-ac36-df38bfef9d4c
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free lin Form vand Form 3c28475cdf20: P2 M Ground Theory Heights  Heights Lower Bound Free lin Form vand Form 3c28475cdf20
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free lin Form vand Form 3c28475cdf20 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free lin Form vand Form 3c28475cdf20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L153-L156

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_vandForm_3c28475cdf20 (t : VandPair Ψ N j) :
    linForm Ψ N (vandForm Ψ N j t) = X (t.1.1, t.1.2.1) - X (t.1.1, t.1.2.2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«linForm_vandForm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_vandForm_3c28475cdf20
