-- Prove2me | Theorems.hex_80.hex_1e.Thm_AvramDividend_Classical_avram_wave6_03_actual_discounted_ruin_stopped_bounded_predividend_hessian_gaussian_half_drift
-- name    : AvramDividend.Classical.avram_wave6_03_actual_discounted_ruin_stopped_bounded_predividend_hessian_gaussian_half_drift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T00:06:01.80439+00:00
-- url     : https://prove2.me/theorems/801e7b1d-be29-4ca3-b169-6bb041d4ed16
-- title:
--   Localised discounted pre-dividend Hessian has exact original Gaussian sigma-squared-over-two drift without explicit L1 hypotheses
-- statement:
--   On the genuine original zero-jump spectrally negative Levy probability space with arbitrary sigma>=0, discounted controlled reserve prepayment C2 Hessian H=e^(-q*t)*w''(leftLim(x+X.X-rightLimit D)), capped to the smooth positive reserve interior and killed at inclusive original ruin time/horizon, stop at a bounded right-continuous stopping time tau. If the fully stopped discounted weight satisfies only |H|<=K, K>=0, prove both integrability of the half-quadratic true centered source increment and its exact expectation (h*sigma^2/2)*E[H]. Derive L1 hypotheses from source stopped Gaussian MemLp 2, strongly progressive predividend discounted weight and L∞ bound, and use the source stopped-history weighted variance energy. This is an authentic localised finite-cell Ito Gaussian drift factor for the dividend-regulated original surplus, with no σ>0 assumption; no general-jump bracket is claimed.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_89.hex_02.Thm_AvramDividend_Classical_avram_wave6_03_original_source_discounted_ruin_stopped_cap_hessian_predictable
import Theorems.hex_9f.hex_29.Thm_AvramDividend_Classical_avram_wave5_03a_actual_rightCont_stopped_gaussian_increment_MemLp_two
import Theorems.hex_75.hex_f1.Thm_AvramDividend_Classical_avram_wave5_03a_actual_rightCont_stoppedSigma_indep_shifted_source
import Theorems.hex_3b.hex_8f.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_stopped_gaussian_predictable_weighted_variance

open MeasureTheory ProbabilityTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem AvramDividend.Classical.avram_wave6_03_actual_discounted_ruin_stopped_bounded_predividend_hessian_gaussian_half_drift
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hν : X.ν = 0)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (q : ℝ) (T : ℝ≥0)
    (τ : Ω → ℝ≥0)
    (hτ : ∀ s : ℝ≥0, MeasurableSet[𝓕.rightCont s] {ω : Ω | τ ω ≤ s})
    (B : ℝ≥0) (hbounded : ∀ ω, τ ω ≤ B)
    (h : ℝ≥0) (K : ℝ) (hK : 0 ≤ K)
    (hHbound : ∀ ω : Ω, |(stoppedValue (fun t ω =>
      if t ≤ T then
        (Real.exp (-(q * (t : ℝ))) *
          (let y := Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t
           if 0 < y ∧ ENNReal.ofReal y < C then iteratedDeriv 2 w y else 0)) *
        (if (t : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
      else 0) (fun ω => (τ ω : WithTop ℝ≥0))) ω| ≤ K) :
    let H : Ω → ℝ := stoppedValue (fun t ω =>
      if t ≤ T then
        (Real.exp (-(q * (t : ℝ))) *
          (let y := Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t
           if 0 < y ∧ ENNReal.ofReal y < C then iteratedDeriv 2 w y else 0)) *
        (if (t : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
      else 0) (fun ω => (τ ω : WithTop ℝ≥0))
    Integrable (fun ω => (1 / 2 : ℝ) * H ω *
      (X.X (τ ω + h) ω - X.X (τ ω) ω - (h : ℝ) * X.c) ^ 2) P ∧
    (∫ ω, (1 / 2 : ℝ) * H ω *
      (X.X (τ ω + h) ω - X.X (τ ω) ω - (h : ℝ) * X.c) ^ 2 ∂P) =
      ((h : ℝ) * X.σ ^ 2 / 2) * (∫ ω, H ω ∂P) := by
  sorry
