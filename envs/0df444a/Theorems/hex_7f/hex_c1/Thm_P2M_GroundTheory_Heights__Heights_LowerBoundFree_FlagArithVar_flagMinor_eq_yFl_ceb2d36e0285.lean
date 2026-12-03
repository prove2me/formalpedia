-- Prove2me | Theorems.hex_7f.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_flagMinor_eq_yFl_ceb2d36e0285
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_flagMinor_eq_yFl_ceb2d36e0285
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T22:58:50.32922+00:00
-- url     : https://prove2.me/theorems/7fc1b3ee-55e4-59c8-a670-35a1ddb8bf5d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var flag Minor eq y Fl ceb2d36e0285: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var flag Minor eq y Fl ceb2d36e0285
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var flag Minor eq y Fl ceb2d36e0285 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var flag Minor eq y Fl ceb2d36e0285 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagArithVar.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagArithVar.lean#L44-L46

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_flagMinor_eq_yFl_ceb2d36e0285 (τ : Ψ) (i : Fin (N - 1)) (S : PluckerBlocks N N i) :
    flagMinor (genMatFr ℚ Ψ N τ) i S = yFl Ψ N ⟨(τ, i), ⟨S.1.orderEmbOfFin S.2, (S.1.orderEmbOfFin S.2).strictMono⟩⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagArithVar».«flagMinor_eq_yFl» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_flagMinor_eq_yFl_ceb2d36e0285
