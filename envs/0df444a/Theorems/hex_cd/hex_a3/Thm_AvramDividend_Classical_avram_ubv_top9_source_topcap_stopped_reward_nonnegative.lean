-- Prove2me | Theorems.hex_cd.hex_a3.Thm_AvramDividend_Classical_avram_ubv_top9_source_topcap_stopped_reward_nonnegative
-- name    : AvramDividend.Classical.avram_ubv_top9_source_topcap_stopped_reward_nonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-07T21:55:13.255245+00:00
-- url     : https://prove2.me/theorems/cda32106-faaa-42ff-be98-fe8b90173242
-- title:
--   Infinite-cap stopped reward is nonnegative from source HJB data
-- statement:
--   For the exact infinite-cap gradient, continuous boundary and cemetery conditions of Avram's original theorem, each original positive-discount stopped value and closed-Iic dividend cash reward is nonnegative pathwise. No a priori global nonnegativity hypothesis is added.
-- source:
--   Direct composition of kernel-certified original topcap global value nonnegativity 5224d9f0 and closed-clock Fsource positivity 16fd752a.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_ubv_top9_source_topcap_stopped_reward_nonnegative
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hTop : C = ⊤)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y)
    (q x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (σ : ℕ → Ω → ℝ≥0) (F : ℕ → Ω → ℝ)
    (hFsource : ∀ k ω, F k ω =
      Real.exp (-(q * (σ k ω : ℝ))) *
        w (if σ k ω = 0 ∨
              (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
          else riskProcess X x D (σ k ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal) :
    ∀ k ω, 0 ≤ F k ω := by sorry
