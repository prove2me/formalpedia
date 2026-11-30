-- Prove2me | Theorems.hex_b3.hex_43.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_flagInt_C_mul_1bbc53ed4553
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_flagInt_C_mul_1bbc53ed4553
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:53:34.627978+00:00
-- url     : https://prove2.me/theorems/b3432b28-4d8e-49c7-8d78-7aa91101fa75
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free flag Int C mul 1bbc53ed4553: P2 M Ground Theory Heights  Heights Lower Bound Free flag Int C mul 1bbc53ed4553
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free flag Int C mul 1bbc53ed4553 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free flag Int C mul 1bbc53ed4553 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L200-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L200-L207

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_flagInt_C_mul_1bbc53ed4553 (c : ℚ) (P : RootPoly Ψ N) : flagInt Ψ N (C c * P) = c * flagInt Ψ N P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«flagInt_C_mul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_flagInt_C_mul_1bbc53ed4553
