-- Prove2me | Theorems.hex_77.hex_bf.Thm_AvramDividend_Classical_avram_jump6_B_finite_activity_expected_positive_clock_reward_budget_case_zeroNu_finitecap
-- name    : AvramDividend.Classical.avram_jump6_B_finite_activity_expected_positive_clock_reward_budget_case_zeroNu_finitecap
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-22T08:26:10.194107+00:00
-- url     : https://prove2.me/theorems/77bfcc81-805e-496b-8cd2-0bf97a2fff38
-- title:
--   Original true stopped positive-clock reward HJB budget: pure Gaussian finite cap; reflected Brownian second-order and local dividend source
-- statement:
--   Case of the exact parent theorem 15815eff under the genuinely additional regime pure Gaussian finite cap; reflected Brownian second-order and local dividend source. Preserve ALL original hypotheses and the original physical τ/W inclusive Iic Cash. Establish event measurability, Term+Cash integrability, and its positive-clock expectation ≤ w x times the exact event probability. This is a direct stochastic calculus obligation and must not assume the expected bound.
-- source:
--   Parent 15815eff-2c54-41e3-97a6-d216a3efb8d8: four exhaustive analytically distinct regimes (ν=0 or ≠0, C=⊤ or ≠⊤).

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_jump6_B_finite_activity_expected_positive_clock_reward_budget_case_zeroNu_finitecap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hxpos : 0 < x)
    (k : ℕ) (hk : 0 < k)
    (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω =
      (min (ruinTime X x D ω) (k : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨
      (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in
      paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hCashI : Integrable Cash P)
    (hNuZero : X.ν = 0) (hFiniteCap : C ≠ ⊤) :
    MeasurableSet {ω : Ω | τ ω ≠ 0} ∧
    Integrable (fun ω => Term ω + Cash ω) P ∧
    (∫ ω in {η : Ω | τ η ≠ 0}, Term ω + Cash ω ∂P) ≤
      w x * (P {η : Ω | τ η ≠ 0}).toReal := by sorry
