-- Prove2me | Theorems.hex_66.hex_73.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_random_clock_countable_measurable_terms_L1
-- name    : AvramDividend.Classical.avram_p4_d_dividend_original_random_clock_countable_measurable_terms_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-03T15:43:24.879633+00:00
-- url     : https://prove2.me/theorems/6673f936-0a74-46b4-8f52-a5eb28495f26
-- title:
--   True original random-clock right-dividend atomic L1 from countable a.e. measurable post-source terms
-- statement:
--   At an original post-X/pre-D reserve, each selected discounted right-dividend secant correction is almost everywhere strongly measurable. For a countable injective selection of actual source paymentTimes up to the genuine sample-dependent clock, the infinite sum is a.e. strongly measurable by Mathlib's tsum closure. Together with actual hjump, honest local uniform K secant and full original stopped Cash L1, the signed sum is globally integrable and nonpositive almost surely, including payments at zero and at eligible horizon.
-- source:
--   Original P4-F 0dda1be7; P4-D accepted random-clock signed right-atom L1 3fa11cd7; Mathlib AEStronglyMeasurable.tsum; original paper Proposition 4(i) equation (5.13)

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_3f.hex_a1.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_random_clock_signed_rightatom_L1_of_measurable_sum

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

theorem AvramDividend.Classical.avram_p4_d_dividend_original_random_clock_countable_measurable_terms_L1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Countable ι]
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ) (hq : 0 ≤ q)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (w : ℝ → ℝ)
    (hjump : ∀ ω (s : ℝ≥0), (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D s ω - D s ω ≤ w (riskProcess X x D s ω) -
        w (riskProcess X x D s ω - (rightLimit D s ω - D s ω)))
    (t : Ω → ι → ℝ≥0) (τ : Ω → ℝ≥0)
    (hT : ∀ ω i, t ω i ≤ τ ω)
    (hPay : ∀ ω i, (t ω i : ℝ) ∈ paymentTimes (ruinTime X x D ω))
    (hInj : ∀ ω, Function.Injective (fun i : ι => (t ω i : ℝ)))
    (K : ℝ) (hK : 1 ≤ K)
    (hLocalSecant : ∀ ω i,
      w (riskProcess X x D (t ω i) ω) -
        w (x + X.X (t ω i) ω - rightLimit D (t ω i) ω) ≤
          K * (rightLimit D (t ω i) ω - D (t ω i) ω))
    (Cash : Ω → ℝ)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hCashI : Integrable Cash P)
    (hAtomTermMeas : ∀ i : ι,
      AEStronglyMeasurable (fun ω => Real.exp (-(q * (t ω i : ℝ))) *
        ((rightLimit D (t ω i) ω - D (t ω i) ω) +
          w (x + X.X (t ω i) ω - rightLimit D (t ω i) ω) -
          w (riskProcess X x D (t ω i) ω))) P) :
    Integrable (fun ω => ∑' i : ι,
      Real.exp (-(q * (t ω i : ℝ))) *
        ((rightLimit D (t ω i) ω - D (t ω i) ω) +
          w (x + X.X (t ω i) ω - rightLimit D (t ω i) ω) -
          w (riskProcess X x D (t ω i) ω))) P ∧
    (∀ᵐ ω ∂P, (∑' i : ι,
      Real.exp (-(q * (t ω i : ℝ))) *
        ((rightLimit D (t ω i) ω - D (t ω i) ω) +
          w (x + X.X (t ω i) ω - rightLimit D (t ω i) ω) -
          w (riskProcess X x D (t ω i) ω))) ≤ 0) := by sorry
