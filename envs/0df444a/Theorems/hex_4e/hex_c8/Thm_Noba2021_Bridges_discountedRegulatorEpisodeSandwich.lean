-- Prove2me | Theorems.hex_4e.hex_c8.Thm_Noba2021_Bridges_discountedRegulatorEpisodeSandwich
-- name    : Noba2021.Bridges.discountedRegulatorEpisodeSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:45:11.882931+00:00
-- url     : https://prove2.me/theorems/4ec8fab8-d07b-5f15-a116-cea7a6c4dd6c
-- title:
--   Discounted regulator cash bounded by upper and lower episode sums
-- statement:
--   Cover the regulator measure by narrow-band episodes with mass at most the width increment. On disjoint wide-band episodes the mass is at least that increment; earliest and latest discounts give the two bounds.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedRegulatorEpisodeSandwich (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (ε : ℝ≥0∞)
    (A B : ℕ → Set ℝ) (u l : ℕ → ℝ≥0∞)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hC : μ (⋃ i, A i)ᶜ = 0) (hDisj : Pairwise (Disjoint on B))
    (hAm : ∀ i, μ (A i) ≤ ε) (hBm : ∀ i, ε ≤ μ (B i))
    (hU : ∀ i t, t ∈ A i → f t ≤ u i)
    (hL : ∀ i t, t ∈ B i → l i ≤ f t) :
    ε*(∑' i, l i) ≤ (∫⁻ t, f t ∂μ) ∧
      (∫⁻ t, f t ∂μ) ≤ ε*(∑' i, u i) := by sorry
