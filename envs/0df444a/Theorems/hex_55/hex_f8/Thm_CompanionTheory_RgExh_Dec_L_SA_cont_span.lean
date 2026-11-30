-- Prove2me | Theorems.hex_55.hex_f8.Thm_CompanionTheory_RgExh_Dec_L_SA_cont_span
-- name    : CompanionTheory.RgExh.Dec.L.SA.cont_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:02:45.599166+00:00
-- url     : https://prove2.me/theorems/55f8acc1-65c8-5de5-863a-5e3424a3df25
-- title:
--   SA: cont span
-- statement:
--   The SA construction uses the cont span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L15-L22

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

theorem CompanionTheory.RgExh.Dec.L.SA.cont_span {Y : Type*} [TopologicalSpace Y] (φ : Y → M) (hG : ∀ p, Continuous fun y => G p (φ y)) :
    ∀ f ∈ Submodule.span ℂ (Set.range G), Continuous fun y => f (φ y) := by sorry
