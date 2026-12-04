-- Prove2me | Theorems.hex_93.hex_5d.Thm_CompanionTheory_RgExh_Dec_J_along
-- name    : CompanionTheory.RgExh.Dec.J.along
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:52:44.044272+00:00
-- url     : https://prove2.me/theorems/935d6880-b7d3-5df2-834e-e6cbd7c19fab
-- title:
--   J: along
-- statement:
--   The J construction uses the along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/InfinitesimalCharacterPaths/HasCharPath.lean#L26-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/InfinitesimalCharacterPaths/HasCharPath.lean#L26-L62

import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_4a.hex_11.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_HasCharPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
set_option maxHeartbeats 1000000

theorem CompanionTheory.RgExh.Dec.J.along (hT : Transport) (hSC : StepChar) (hTD : TensDecomp) (hFF : FamFilt) (hSF : StepFam)
    (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ) (μ : MeasureTheory.Measure (ReciprocityTheory.ChartRestriction.DS.S7.UJ ε))
    (hA : IsGrad ε A) (hμ : IsParHaar ε A μ) (B : GradBasis A) :
    ∀ (ss : List (Fin n)) (X : GMod n) (ι : Type) (c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ))
      (χ : Fin n → ℂ) (Λ : Set (Fin n → Fin 3)) (F : Filt X A),
      IsCoefFam ε X c → (∀ s u, u ∈ F.N s ↔ u ∈ NSet ε c A μ s) → HasChar X χ → GoodPath χ ss → PP F B χ Λ →
      ∃ F' : Filt (path X χ ss) A,
        (∀ s u, u ∈ F'.N s ↔ u ∈ NSet ε (fun p : ι × List (Fin n) => pathCoef X (c p.1) χ ss p.2) A μ s) ∧
        PP F' B (pathEnd χ ss) (moveIter χ Λ ss) := by sorry
