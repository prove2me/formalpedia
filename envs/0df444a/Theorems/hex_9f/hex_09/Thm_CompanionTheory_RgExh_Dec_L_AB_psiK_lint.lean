-- Prove2me | Theorems.hex_9f.hex_09.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_lint
-- name    : CompanionTheory.RgExh.Dec.L.AB.psiK_lint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:05:08.150772+00:00
-- url     : https://prove2.me/theorems/9f09e79d-ab19-5eff-95f0-3ef725d4610b
-- title:
--   AB: psi K lint
-- statement:
--   The AB construction uses the psi K lint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/ContinuousHs.lean#L106-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/ContinuousHs.lean#L106-L118

import Definitions.hex_40.hex_f0.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_HsConjTranspose
import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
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
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem CompanionTheory.RgExh.Dec.L.AB.psiK_lint (q : Matrix (Fin n) (Fin n) ℂ → ℂ) (w : ℝ) (T : Finset (Matrix (Fin n) (Fin n) ℂ → ℂ)) (Cf : ℝ)
    (hd : ∀ (g : S7.UJ ε) (k k' : S7.KG ε), ‖q (S7.toMK k * S7.toM g * S7.toMK k')‖ ^ 2 ≤ Cf * ∑ h ∈ T, ‖h (S7.toM g)‖ ^ 2)
    (hT : ∀ h ∈ T, LevelF ε h w) (hTc : ∀ h ∈ T, Continuous fun g : S7.UJ ε => h (S7.toM g)) :
    ∫⁻ g : S7.UJ ε, PsiK ε q w (S7.toM g) ∂Measure.haar < ⊤ := by sorry
