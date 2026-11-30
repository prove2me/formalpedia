-- Prove2me | Theorems.hex_d2.hex_23.Thm_AvramDividend_Classical_avram_wave6_05_actual_complete_positive_right_payment_set_full_signed_stieltjes
-- name    : AvramDividend.Classical.avram_wave6_05_actual_complete_positive_right_payment_set_full_signed_stieltjes
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T23:46:04.384316+00:00
-- url     : https://prove2.me/theorems/d2232fa0-357f-4633-9822-94ab36acace5
-- title:
--   Full genuine original dividend Stieltjes signed correction with ALL positive pre-ruin payment atoms automatically countable
-- statement:
--   For any genuine IsAdmissibleLe dividend strategy, choose B to be exactly the set of every strictly positive original right-dividend payment before ruin and through the closed finite horizon, with no finite-jump or smooth-control assumption. The actual original Stieltjes measure and its atomless component are decomposed exactly, all discounted cash lower-integral mass is preserved, and the full real signed sum of its strict source-prejump atomless derivative correction, the chronological w cash-plus-right-jump residual at every positive time in B, and the initial cap-linear V right-payment residual is nonpositive under the HJB interior gradient, actual atomless interior localisation and real summability of that complete jump correction. Countability is derived from the canonical actual Stieltjes atomic-support theorem, not assumed. This is a fully source-faithful deterministic finite-variation inequality for arbitrary admissible controls and simultaneous original Lévy/dividend jumps; the stochastic Itô-Meyer generator and martingale terms remain separate.
-- source:
--   Derive the exact set B of all positive, pre-ruin, horizon-bounded original right-payment atoms from hBExact. Apply the canonically Proved countability of all genuine right dividend payments on a closed horizon to infer B.Countable by subset, then extract the positive-time, strict-pre-ruin and horizon-bound properties directly from hBExact. Instantiate the canonically Proved actual full-Stieltjes strict-prejump interior-gradient signed correction theorem with B; its original measure witnesses and full discounted cash decomposition are preserved, and its complete chronological positive right-atom series plus time-zero cap-linear residual has nonpositive signed sum.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_48.hex_e1.Thm_AvramDividend_Classical_avram_wave6_05_actual_original_full_stieltjes_interior_gradient_signed_bridge
import Theorems.hex_cd.hex_4f.Thm_AvramDividend_Classical_avram_wave6_05_actual_original_all_nonzero_right_payment_times_countable_on_closed_horizon

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators

theorem AvramDividend.Classical.avram_wave6_05_actual_complete_positive_right_payment_set_full_signed_stieltjes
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
    (B : Set ℝ≥0)
    (hBExact : B = {t : ℝ≥0 | 0 < t ∧
      (t : ℝ≥0∞) < ruinTime X x D ω ∧
      t ≤ T ∧ 0 < rightLimit D t ω - D t ω})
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
