-- Prove2me | Theorems.hex_cb.hex_92.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_ge
-- name    : CompanionTheory.RgExh.Dec.L.AB.psiK_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:05:08.237232+00:00
-- url     : https://prove2.me/theorems/cb928b79-b7eb-53bd-9992-a00862eda66a
-- title:
--   AB: psi K ge
-- statement:
--   The AB construction uses the psi K ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/ContinuousHs.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/ContinuousHs.lean#L76-L82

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

theorem CompanionTheory.RgExh.Dec.L.AB.psiK_ge (q : Matrix (Fin n) (Fin n) ℂ → ℂ) (w : ℝ) (g : S7.UJ ε) :
    ‖q (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w) ≤ PsiK ε q w (S7.toM g) := by sorry
