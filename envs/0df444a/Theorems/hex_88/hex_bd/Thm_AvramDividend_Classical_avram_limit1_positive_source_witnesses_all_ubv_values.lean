-- Prove2me | Theorems.hex_88.hex_bd.Thm_AvramDividend_Classical_avram_limit1_positive_source_witnesses_all_ubv_values
-- name    : AvramDividend.Classical.avram_limit1_positive_source_witnesses_all_ubv_values
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T18:15:34.386324+00:00
-- url     : https://prove2.me/theorems/88bde7ed-048e-412f-908f-9d497f77c641
-- title:
--   Positive original UBV source witnesses suffice for all capped and unrestricted values including zero reserve
-- statement:
--   For the unchanged original UBV Levy model, source-exact measurable positive-integer clipped ruin-clock W, cash, terminal and centred signed martingale/drift evidence need be supplied only for strictly positive initial reserves. The previously Proved LIMIT-1 positive source-to-perpetual theorem yields each positive reserve dividendValue bound via nonnegative terminal budgets and the exact full-Stieltjes limit. The independently Proved zero-reserve branch closes x=0, including its right-payment atom. The positive-and-zero value adapter yields all capped and, at C=top, unrestricted valueFunction bounds. No source stochastic proof, ruin mass cancellation, equality-in-law, terminal vanishing or extra HJB generator assumption is introduced.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_53.hex_d4.Thm_AvramDividend_Classical_avram_limit1_ubv_uniform_positive_source_to_dividendValue
import Theorems.hex_a0.hex_02.Thm_AvramDividend_Classical_avram_limit1_ubv_positive_and_zero_to_all_values

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem AvramDividend.Classical.avram_limit1_positive_source_witnesses_all_ubv_values
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : ¬ X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (hEvidence : ∀ x : ℝ, 0 < x → ENNReal.ofReal x ≤ C →
      ∀ (D : ℝ≥0 → Ω → ℝ), IsAdmissibleLe X x C D →
      ∀ k : ℕ, 0 < k →
      ∃ (τ : Ω → ℝ≥0) (W Cash Term : Ω → ℝ),
        (∀ ω, τ ω =
          (min (ruinTime X x D ω) (k : ℝ≥0∞)).toNNReal) ∧
        Measurable (fun ω => (τ ω : ℝ)) ∧
        (∀ ω, W ω = if τ ω = 0 ∨
          (τ ω : ℝ≥0∞) < ruinTime X x D ω
          then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
          else riskProcess X x D (τ ω) ω) ∧
        (∀ ω, Cash ω = (∫⁻ s in
          paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s)))
            ∂(dividendMeasure D ω)).toReal) ∧
        (∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω)) ∧
        Integrable Cash P ∧
        (∃ M G H : Ω → ℝ,
          Integrable M P ∧ Integrable G P ∧ Integrable H P ∧
          (∫ ω, M ω ∂P) = 0 ∧
          (∀ᵐ ω ∂P, G ω + H ω ≤ 0) ∧
          (∀ᵐ ω ∂P, Term ω + Cash ω ≤
            w x + M ω + G ω + H ω))) :
    (∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ≤ C →
      valueFunctionLe X q C x ≤ ENNReal.ofReal (w x)) ∧
    (C = ⊤ → ∀ x : ℝ, 0 ≤ x →
      valueFunction X q x ≤ ENNReal.ofReal (w x)) := by sorry
