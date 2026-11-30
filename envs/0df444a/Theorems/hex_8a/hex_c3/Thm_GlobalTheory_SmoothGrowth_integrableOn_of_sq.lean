-- Prove2me | Theorems.hex_8a.hex_c3.Thm_GlobalTheory_SmoothGrowth_integrableOn_of_sq
-- name    : GlobalTheory.SmoothGrowth.integrableOn_of_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:59:56.726987+00:00
-- url     : https://prove2.me/theorems/8ac33ec6-ee16-5888-97de-b43ae318765f
-- title:
--   Smooth Growth: integrable On of sq
-- statement:
--   The Smooth Growth construction uses the integrable On of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionSmoothL2.lean#L19-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionSmoothL2.lean#L19-L47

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
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.SmoothGrowth.integrableOn_of_sq {X : Type} [MeasurableSpace X] (μ : Measure X) (U : Set X) (hU : μ U ≠ ⊤)
    (h : X → ℂ) (hm : AEStronglyMeasurable h μ) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∫⁻ g in U, (‖h g‖₊ : ENNReal) ^ 2 ∂μ ≤ ENNReal.ofReal (c ^ 2)) :
    IntegrableOn h U μ ∧ ∫ g in U, ‖h g‖ ∂μ ≤ c * Real.sqrt (μ U).toReal := by sorry
