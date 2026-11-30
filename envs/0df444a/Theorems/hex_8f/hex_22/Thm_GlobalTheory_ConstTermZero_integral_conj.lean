-- Prove2me | Theorems.hex_8f.hex_22.Thm_GlobalTheory_ConstTermZero_integral_conj
-- name    : GlobalTheory.ConstTermZero.integral_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:26:17.745357+00:00
-- url     : https://prove2.me/theorems/8f22a75e-d2be-5de4-90ae-a827fa6baf5c
-- title:
--   Const Term Zero: integral conj
-- statement:
--   The Const Term Zero construction uses the integral conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRepFormalDegreeBound.lean#L172-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRepFormalDegreeBound.lean#L172-L177

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCutoffFibreIntegralOneSubgroupStatement
import Definitions.hex_1c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiableStatement
import Definitions.hex_8e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBoundStatement
import Definitions.hex_96.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusModulusUnipotentRadicalUnitaryGroupStatement
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeffEqZeroOfLipschitzUnitaryFlowDecayStatement
import Definitions.hex_cc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroupStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecayOfMemSpan
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDecay
import Definitions.hex_69.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepFormalDegreeBound
import Theorems.hex_94.hex_d8.Thm_GlobalTheory_TorusLip_integral_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ConstTermZero
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.ConstTermZero.integral_conj {ν : Measure G} {x : G} {t : ℝ}
    (h : ν.map (fun m => x * m * x⁻¹) = ENNReal.ofReal (Real.exp t) • ν) (f : G → ℂ) (hf : Continuous f) :
    ∫ m, f (x * m * x⁻¹) ∂ν = (Real.exp t : ℂ) * ∫ m, f m ∂ν := by sorry
