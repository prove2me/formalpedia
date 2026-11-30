-- Prove2me | Theorems.hex_7c.hex_18.Thm_CompanionTheory_RgExh_Dec_L_SA_absorb
-- name    : CompanionTheory.RgExh.Dec.L.SA.absorb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:59:59.055209+00:00
-- url     : https://prove2.me/theorems/7c18e8cb-d059-513c-952c-26de7bbe7287
-- title:
--   SA: absorb
-- statement:
--   The SA construction uses the absorb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/Imports.lean#L30-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/Imports.lean#L30-L56

import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_00.hex_8d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Imports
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

theorem CompanionTheory.RgExh.Dec.L.SA.absorb {M α : Type*} (S : Submodule ℂ (M → ℂ)) (I : Finset α) (h : α → (M → ℂ))
    (hS : ∀ i ∈ I, h i ∈ S) (e : ℕ) (he : 1 ≤ e) :
    ∃ T : Finset (M → ℂ), (∀ f ∈ T, f ∈ S) ∧ ∀ x, ∑ i ∈ I, ‖h i x‖ ^ e ≤ ∑ f ∈ T, ‖f x‖ ^ e := by sorry
