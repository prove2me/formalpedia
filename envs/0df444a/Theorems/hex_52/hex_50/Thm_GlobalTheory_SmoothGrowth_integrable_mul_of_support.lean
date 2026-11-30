-- Prove2me | Theorems.hex_52.hex_50.Thm_GlobalTheory_SmoothGrowth_integrable_mul_of_support
-- name    : GlobalTheory.SmoothGrowth.integrable_mul_of_support
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:04:41.185136+00:00
-- url     : https://prove2.me/theorems/5250e478-cf9e-5d8c-8845-af0a86d1c4a1
-- title:
--   Smooth Growth: integrable mul of support
-- statement:
--   The Smooth Growth construction uses the integrable mul of support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionSmoothL2.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionSmoothL2.lean#L49-L60

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_c0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightConvolutionOperatorAeEqIntegralAdelicStatement
import Definitions.hex_90.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeLipschitzPropertiesStatement
import Definitions.hex_0d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitaryStatement
import Definitions.hex_20.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalL2BoundHeightStatement
import Definitions.hex_14.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConvolutionSmoothL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothGrowth

theorem GlobalTheory.SmoothGrowth.integrable_mul_of_support {X : Type} [MeasurableSpace X] (μ : Measure X) (U : Set X)
    (hU : MeasurableSet U) (h φ : X → ℂ) (hφ : AEStronglyMeasurable φ μ) (M : ℝ) (hM : ∀ x, ‖φ x‖ ≤ M)
    (hs : ∀ x, x ∉ U → φ x = 0) (hi : IntegrableOn h U μ) :
    Integrable (fun g => φ g * h g) μ ∧ ‖∫ g, φ g * h g ∂μ‖ ≤ M * ∫ g in U, ‖h g‖ ∂μ := by sorry
