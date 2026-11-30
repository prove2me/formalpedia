-- Prove2me | Theorems.hex_65.hex_bf.Thm_CompanionTheory_RgExh_Dec_L_SA_dom_span
-- name    : CompanionTheory.RgExh.Dec.L.SA.dom_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:02:45.5092+00:00
-- url     : https://prove2.me/theorems/65bff1d6-aedc-58af-9f93-9dbdc24293da
-- title:
--   SA: dom span
-- statement:
--   The SA construction uses the dom span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L24-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L24-L75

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
variable {M ι : Type*} (G : ι → (M → ℂ))

theorem CompanionTheory.RgExh.Dec.L.SA.dom_span {β : Type*} (L R : β → M)
    (hG : ∀ p, ∃ (T : Finset ι) (Cf : ℝ), ∀ b, ‖G p (L b)‖ ^ 2 ≤ Cf * ∑ q ∈ T, ‖G q (R b)‖ ^ 2) :
    ∀ f ∈ Submodule.span ℂ (Set.range G), ∃ (T : Finset (M → ℂ)) (Cf : ℝ),
      (∀ h ∈ T, h ∈ Submodule.span ℂ (Set.range G)) ∧ ∀ b, ‖f (L b)‖ ^ 2 ≤ Cf * ∑ h ∈ T, ‖h (R b)‖ ^ 2 := by sorry
