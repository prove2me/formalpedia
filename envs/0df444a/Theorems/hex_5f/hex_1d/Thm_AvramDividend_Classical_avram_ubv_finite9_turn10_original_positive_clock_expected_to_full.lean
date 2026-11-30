-- Prove2me | Theorems.hex_5f.hex_1d.Thm_AvramDividend_Classical_avram_ubv_finite9_turn10_original_positive_clock_expected_to_full
-- name    : AvramDividend.Classical.avram_ubv_finite9_turn10_original_positive_clock_expected_to_full
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-07T23:31:09.278723+00:00
-- url     : https://prove2.me/theorems/5f1da7a2-87d7-4ad6-8143-4f7d48c9012f
-- title:
--   Original stopped Lévy reward full expected upper bound from its strictly positive-clock conditional estimate
-- statement:
--   The actual spectrally negative Lévy source, admissible capped dividend strategy, strict pre-ruin right payments, and arbitrary right-continuous stopping times are unchanged. If every original stopped discounted reward is integrable and satisfies its probability-weighted expected upper bound on the strictly positive-clock event, then every full stopped expected reward is at most w(x). This uses the proved physical time-zero payment bound and does not assume a finite cap.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_1c.hex_02.Thm_AvramDividend_Classical_avram_p4_f12_stopped_nonnegative_clock_zero_event_measurable
import Theorems.hex_58.hex_1f.Thm_AvramDividend_Classical_avram_ubv_loc6_original_zero_clock_exact_physical_F_le
import Theorems.hex_4e.hex_4d.Thm_AvramDividend_Classical_avram_ubv_finite9_turn10_clock_partition_mean_upper

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_ubv_finite9_turn10_original_positive_clock_expected_to_full
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (w : ℝ → ℝ) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω -
            (rightLimit D t ω - D t ω)))
    (σ : ℕ → Ω → ℝ≥0) (F : ℕ → Ω → ℝ)
    (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hFsource : ∀ k ω, F k ω =
      Real.exp (-(q * (σ k ω : ℝ))) *
        w (if σ k ω = 0 ∨
              (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
          else riskProcess X x D (σ k ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hFI : ∀ k, Integrable (F k) P)
    (hpositive : ∀ k,
      (∫ ω in {ω : Ω | σ k ω ≠ 0}, F k ω ∂P) ≤
        w x * (P {ω : Ω | σ k ω ≠ 0}).toReal) :
    ∀ k, (∫ ω, F k ω ∂P) ≤ w x := by sorry
