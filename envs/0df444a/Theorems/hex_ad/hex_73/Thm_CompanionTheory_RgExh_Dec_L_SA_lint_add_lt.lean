-- Prove2me | Theorems.hex_ad.hex_73.Thm_CompanionTheory_RgExh_Dec_L_SA_lint_add_lt
-- name    : CompanionTheory.RgExh.Dec.L.SA.lint_add_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:02:38.59625+00:00
-- url     : https://prove2.me/theorems/ad7309f1-8358-5ea5-996e-e344c9a45372
-- title:
--   SA: lint add lt
-- statement:
--   The SA construction uses the lint add lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L88-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L88-L103

import Definitions.hex_00.hex_8d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Imports
import Definitions.hex_d5.hex_89.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.SA
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS

theorem CompanionTheory.RgExh.Dec.L.SA.lint_add_lt {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : α → ℂ) (w : α → ℝ≥0∞)
    (hf : AEMeasurable (fun a => ‖f a‖ₑ ^ 2 * w a) μ)
    (hF : ∫⁻ a, ‖f a‖ₑ ^ 2 * w a ∂μ < ⊤) (hG : ∫⁻ a, ‖g a‖ₑ ^ 2 * w a ∂μ < ⊤) :
    ∫⁻ a, ‖f a + g a‖ₑ ^ 2 * w a ∂μ < ⊤ := by sorry
