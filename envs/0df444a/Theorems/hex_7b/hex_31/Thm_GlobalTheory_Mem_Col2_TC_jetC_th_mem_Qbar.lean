-- Prove2me | Theorems.hex_7b.hex_31.Thm_GlobalTheory_Mem_Col2_TC_jetC_th_mem_Qbar
-- name    : GlobalTheory.Mem.Col2.TC.jetC_th_mem_Qbar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:53:52.934293+00:00
-- url     : https://prove2.me/theorems/7b31274e-9a46-56ed-9b4e-1efdfc499a20
-- title:
--   TC: jet C th mem Qbar
-- statement:
--   The TC construction uses the jet C th mem Qbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueKernelJetsLiftDegreesAlgebraic.lean#L33-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueKernelJetsLiftDegreesAlgebraic.lean#L33-L110

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_0d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnPeriodLatticeVacuumSmoothStatement
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntAtOfLocTop
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_b0.hex_10.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThind
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_fa.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValPowClassNumber
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdStdBot
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NuRowSuccEqWt
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_71.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueKernelJetsLiftDegreesAlgebraic
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory.LvT.Built.KMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Col2.TC.jetC_th_mem_Qbar : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (Qp : I.ι → Finset ℕ)
    (O : ∀ u a, GL3Theta.LiftObj (I.rec7 l Z) ((I.rec7 l Z).chTw u a)), I.StdO l Z Qp O → ColIn.JetsIn I →
    ∀ u μ i, i < B.R.m → ∀ (c : ((I.rec7 l Z).chTw u μ).cls i) (c' : ((I.rec7 l Z).chTw u μ).cls (i + 1))
      (m : DVar (I.rec7 l Z).what₂.Tau ((I.rec7 l Z).R.N i) ((I.rec7 l Z).R.N (i + 1)) →₀ ℕ),
      (∀ τ, ∑ β, ∑ α, m (τ, β, α) = ∑ r, nuT (I.rec7 l Z) u i τ r) → jetC (O u μ).dgen ((O u μ).Th i c c') m ∈ Qbar := by sorry
