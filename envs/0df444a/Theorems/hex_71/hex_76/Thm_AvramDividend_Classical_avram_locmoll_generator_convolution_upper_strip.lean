-- Prove2me | Theorems.hex_71.hex_76.Thm_AvramDividend_Classical_avram_locmoll_generator_convolution_upper_strip
-- name    : AvramDividend.Classical.avram_locmoll_generator_convolution_upper_strip
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:39:08.865626+00:00
-- url     : https://prove2.me/theorems/7176b4a1-4829-53bc-b987-623a7572375f
-- title:
--   One-sided convolution preserves a uniform generator upper bound supported on an upper strip
-- statement:
--   A generator residual bounded above by a nonnegative constant above an interior threshold and by zero below it retains that bound after one-sided smooth convolution. The derivative and jump integral interchanges do not require a sign assumption.
-- source:
--   Generalisation of accepted convolution interchange, supporting finite-cap verification.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_generator_convolution_upper_strip
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (w V ρ : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (δ : ℝ) (hδ : 0 < δ)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (b K : ℝ) (hK : 0 ≤ K)
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.generator w y - q * w y ≤ if y ≤ b then 0 else K)
    (hVeq : ∀ y : ℝ, ENNReal.ofReal y ≤ C → V y = w y)
    (hVmono : Monotone V) (hVnonneg : ∀ y, 0 ≤ V y)
    (hVzero : ∀ y < 0, V y = 0)
    (hρI : Integrable ρ) (hρnorm : (∫ r, ρ r) = 1)
    (hρpos : 0 ≤ᵐ[volume] ρ)
    (hρsupport : ∀ᵐ r ∂volume, ρ r ≠ 0 →
      r ∈ Icc (δ / 3) (2 * (δ / 3)))
    (hρsmooth : ContDiff ℝ 2 ρ) (hρcompact : HasCompactSupport ρ)
    (hI : ∀ y : ℝ, Integrable (fun r => ρ r * V (y - r)))
    (hg : ContDiff ℝ 2 (fun y => ∫ r, ρ r * V (y - r))) :
    ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable (fun t => ∫ r, ρ r * V (t - r)) y ∧
      X.generator (fun t => ∫ r, ρ r * V (t - r)) y -
        q * (∫ r, ρ r * V (y - r)) ≤ (if y ≤ b then 0 else K) := by sorry
