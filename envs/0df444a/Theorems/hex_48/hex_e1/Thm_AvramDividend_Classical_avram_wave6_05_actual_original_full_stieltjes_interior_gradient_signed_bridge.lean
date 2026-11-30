-- Prove2me | Theorems.hex_48.hex_e1.Thm_AvramDividend_Classical_avram_wave6_05_actual_original_full_stieltjes_interior_gradient_signed_bridge
-- name    : AvramDividend.Classical.avram_wave6_05_actual_original_full_stieltjes_interior_gradient_signed_bridge
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T21:11:46.334429+00:00
-- url     : https://prove2.me/theorems/48e15f54-f747-48fb-9f15-9f02ae7a538b
-- title:
--   Original actual full Stieltjes diffuse and chronological jump signed correction from strict-prejump interior localisation
-- statement:
--   For every genuine original IsAdmissibleLe dividend strategy, exhibit the exact closed-horizon Stieltjes atomic/atomless decomposition, including initial and horizon-end right-payment atoms, and the exact discounted cash lower-integral split. If the actual original strict source-prejump controlled reserve is strictly positive and below the cap almost everywhere under the genuine atomless dividend Stieltjes component on ruin-stopped payment times, the HJB interior gradient bound w'≥1 directly implies a nonpositive real signed sum of that diffuse component, any countable summable positive-time original right-payment w residuals inside the horizon, and the cap-linear V residual at time zero. No separate a.e. derivative hypothesis, no dividend smoothness/finite-jump restriction, and no re-selection of a random measure is made. This includes singular-continuous payments and simultaneous original Lévy and dividend jumps.
-- source:
--   Apply the accepted actual-measure full Stieltjes diffuse-plus-positive-jumps-plus-initial-V signed bridge. Its exact same witnesses and complete discounted lintegral split are retained. The almost-everywhere strict original source-prejump interior localisation directly yields the required a.e. derivative inequality by the theorem's HJB gradient hypothesis. Conclude via the accepted bridge, without changing the measure or the stochastic source jump convention.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7b.hex_4f.Thm_AvramDividend_Classical_avram_wave6_05_actual_original_diffuse_positive_jumps_initial_signed_bridge

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators

theorem AvramDividend.Classical.avram_wave6_05_actual_original_full_stieltjes_interior_gradient_signed_bridge
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (q : ℝ) (w V : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y →
      ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (hVtop : C = ⊤ → ∀ y : ℝ, V y = w y)
    (hVfinite : C ≠ ⊤ → ∀ y : ℝ,
      V y = if y ≤ C.toReal then w y
        else w C.toReal + (y - C.toReal))
    (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x C D)
    (ω : Ω) (T : ℝ≥0)
    (B : Set ℝ≥0) (hBCount : B.Countable)
    (hB : ∀ t : B, 0 < (t : ℝ≥0) ∧
      ((t : ℝ≥0) : ℝ≥0∞) < ruinTime X x D ω)
    (hBWithin : ∀ t : B, (t : ℝ≥0) ≤ T)
    (hSummable : Summable (fun t : B =>
      Real.exp (-(q * ((t : ℝ≥0) : ℝ))) *
        ((rightLimit D (t : ℝ≥0) ω - D (t : ℝ≥0) ω) +
          w (riskProcess X x D (t : ℝ≥0) ω -
            (rightLimit D (t : ℝ≥0) ω - D (t : ℝ≥0) ω)) -
          w (riskProcess X x D (t : ℝ≥0) ω)))) :
    let μ : Measure ℝ :=
      (dividendMeasure D ω).restrict (Icc (0 : ℝ) (T : ℝ))
    ∃ (A : Set ℝ) (μatom μdiffuse : Measure ℝ),
      A.Countable ∧ MeasurableSet A ∧
      μ = μatom + μdiffuse ∧
      μatom = Measure.sum (fun t : A => μ {(t : ℝ)} • Measure.dirac (t : ℝ)) ∧
      μatom Aᶜ = 0 ∧ NullSingletonClass μdiffuse ∧
      (∀ t : ℝ≥0, t ≤ T →
        μ {(t : ℝ)} =
          ENNReal.ofReal (rightLimit D t ω - D t ω)) ∧
      ((∫⁻ s, ENNReal.ofReal (Real.exp (-(q * s))) ∂μ) =
        (∫⁻ s, ENNReal.ofReal (Real.exp (-(q * s))) ∂μatom) +
        (∫⁻ s, ENNReal.ofReal (Real.exp (-(q * s))) ∂μdiffuse)) ∧
      ((∀ᵐ s ∂μdiffuse.restrict
          (paymentTimes (ruinTime X x D ω) ∩ Icc (0 : ℝ) (T : ℝ)),
        0 < (x +
          Function.leftLim (fun r : ℝ≥0 => X.X r ω) s.toNNReal -
          rightLimit D s.toNNReal ω) ∧
        ENNReal.ofReal (x +
          Function.leftLim (fun r : ℝ≥0 => X.X r ω) s.toNNReal -
          rightLimit D s.toNNReal ω) < C) →
        (∫ s in paymentTimes (ruinTime X x D ω) ∩ Icc (0 : ℝ) (T : ℝ),
          Real.exp (-(q * s)) *
            (1 - deriv w (x +
              Function.leftLim (fun r : ℝ≥0 => X.X r ω) s.toNNReal -
              rightLimit D s.toNNReal ω)) ∂μdiffuse) +
        (∑' t : B, Real.exp (-(q * ((t : ℝ≥0) : ℝ))) *
          ((rightLimit D (t : ℝ≥0) ω - D (t : ℝ≥0) ω) +
            w (riskProcess X x D (t : ℝ≥0) ω -
              (rightLimit D (t : ℝ≥0) ω - D (t : ℝ≥0) ω)) -
            w (riskProcess X x D (t : ℝ≥0) ω))) +
        ((rightLimit D 0 ω - D 0 ω) +
          V (riskProcess X x D 0 ω -
            (rightLimit D 0 ω - D 0 ω)) -
          V (riskProcess X x D 0 ω)) ≤ 0) := by sorry
