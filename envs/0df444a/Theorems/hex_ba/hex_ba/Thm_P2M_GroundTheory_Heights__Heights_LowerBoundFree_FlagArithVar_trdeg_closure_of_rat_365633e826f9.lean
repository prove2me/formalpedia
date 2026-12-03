-- Prove2me | Theorems.hex_ba.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_trdeg_closure_of_rat_365633e826f9
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_trdeg_closure_of_rat_365633e826f9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T22:58:50.556567+00:00
-- url     : https://prove2.me/theorems/baba23fc-48ce-5716-bf12-f676249eadbb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var trdeg closure of rat 365633e826f9: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var trdeg closure of rat 365633e8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var trdeg closure of rat 365633e826f9 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var trdeg closure of rat 365633e826f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagArithVar.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagArithVar.lean#L82-L86

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagArithVar
variable (Ψ : Type) (N : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_trdeg_closure_of_rat_365633e826f9 {E : Type} [Field E] {iQ : Algebra ℚ E} (s : Set E) {c : Cardinal}
    (h : @Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) _ _ (IntermediateField.adjoin ℚ s).algebra' = c) :
    Algebra.trdeg ℤ (Subfield.closure s) = c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagArithVar».«trdeg_closure_of_rat» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_trdeg_closure_of_rat_365633e826f9
