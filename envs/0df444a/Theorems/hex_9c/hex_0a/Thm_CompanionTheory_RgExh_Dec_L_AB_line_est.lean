-- Prove2me | Theorems.hex_9c.hex_0a.Thm_CompanionTheory_RgExh_Dec_L_AB_line_est
-- name    : CompanionTheory.RgExh.Dec.L.AB.line_est
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:18:09.906269+00:00
-- url     : https://prove2.me/theorems/9c0ad271-0cd6-5e35-b20d-57d339c9aaaa
-- title:
--   AB: line est
-- statement:
--   The AB construction uses the line est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/LineCurve.lean#L215-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/LineCurve.lean#L215-L297

import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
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
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}

theorem CompanionTheory.RgExh.Dec.L.AB.line_est (hLC : LineChain) (H : Hyp ε S m A ν τ r Z M c₁ R₀ C) (hn : 0 < n) (s : ℝ) (hs : s ≤ 0) (hL : ∀ f ∈ S, LevelF ε f s)
    (c'' : ℝ) (hc0 : 0 < c'') (hc1 : c'' ≤ 1) (j : Fin m) (hz : ∀ z ∈ Z j, z.re ≠ -(r j + s + c''))
    (h : Matrix (Fin n) (Fin n) ℂ → ℂ) (hh : h ∈ S) :
    ∃ (Ψ : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞) (K : ℝ≥0∞), K ≠ ⊤ ∧ Measurable (fun g : S7.UJ ε => Ψ (S7.toM g)) ∧
      (∀ (g : S7.UJ ε) (k : S7.KG ε), Ψ (S7.toM g * S7.toMK k) = Ψ (S7.toM g)) ∧
      ∫⁻ g : S7.UJ ε, Ψ (S7.toM g) ∂Measure.haar < ⊤ ∧
      ∀ᵐ (x : PSub ε (A j)) ∂(ν j), τ j x ∈ Set.Ico 0 1 →
        ENNReal.ofReal (Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ‖h (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t)) ≤
        K * ∫⁻ t : ℝ, Ψ (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) := by sorry
