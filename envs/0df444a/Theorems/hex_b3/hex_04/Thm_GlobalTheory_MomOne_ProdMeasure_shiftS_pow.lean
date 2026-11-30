-- Prove2me | Theorems.hex_b3.hex_04.Thm_GlobalTheory_MomOne_ProdMeasure_shiftS_pow
-- name    : GlobalTheory.MomOne.ProdMeasure.shiftS_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:58:40.527187+00:00
-- url     : https://prove2.me/theorems/b304b0ea-124c-480b-860a-111b8ae8f15f
-- title:
--   Prod Measure: shift S pow
-- statement:
--   The Prod Measure construction uses the shift S pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MeasureOfProducts.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MeasureOfProducts.lean#L46-L51

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_c5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TwistedMeasureMomentsEqShiftedSeriesJetsStatement
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_38.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesMultiplicativeChart
import Definitions.hex_67.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariable
import Definitions.hex_99.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedFDerivProdCoordAt
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
import Definitions.hex_27.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeasureOfProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ProdMeasure
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.ProdMeasure.shiftS_pow {ζ : ℂ_[q]} (hζ : ‖ζ - 1‖ < 1) {f : ℂ_[q]⟦X⟧} (h : Bd 1 f) (a : ℕ) :
    shiftS ζ (f ^ a) = shiftS ζ f ^ a := by sorry
