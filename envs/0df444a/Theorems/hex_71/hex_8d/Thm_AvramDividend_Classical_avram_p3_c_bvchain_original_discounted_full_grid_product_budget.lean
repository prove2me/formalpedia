-- Prove2me | Theorems.hex_71.hex_8d.Thm_AvramDividend_Classical_avram_p3_c_bvchain_original_discounted_full_grid_product_budget
-- name    : AvramDividend.Classical.avram_p3_c_bvchain_original_discounted_full_grid_product_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-03T18:41:08.359237+00:00
-- url     : https://prove2.me/theorems/718dea3e-6c32-4680-95f9-78bf725bab96
-- title:
--   Original BV exact discounted full Stieltjes cash finite-grid product rule
-- statement:
--   On every finite strictly pre-ruin grid of the actual original controlled Lévy source and left-continuous/right-payment strategy, the actual single-discount dividendMeasure cash and discounted postpayment V telescope against left-discounted source-only increments and the exact discrete discount-drift correction at right endpoints. Includes singular-continuous mass and horizon atoms, and correctly preserves simultaneous source jumps before dividend payments. No assumed compensation, boundary occupation or stochastic expectation identity.
-- source:
--   Combine original all-cap full-measure source-frozen interval nonpositivity 333d39f4, original paymentTimes real endpoint discount bound b0153627, exact Stieltjes Ioc rightLimit f9211de0, then apply finite-grid product telescoping. Algebraic and measure source inputs all Proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
open AvramDividend.Classical

theorem AvramDividend.Classical.avram_p3_c_bvchain_original_discounted_full_grid_product_budget
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (w V : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {z : ℝ | 0 < z ∧ ENNReal.ofReal z < C})
    (hw_grad : ∀ z : ℝ, 0 < z →
      ENNReal.ofReal z < C → 1 ≤ deriv w z)
    (hVtop : C = ⊤ → ∀ z : ℝ, V z = w z)
    (hVfinite : C ≠ ⊤ → ∀ z : ℝ,
      V z = if z ≤ C.toReal then w z
        else w C.toReal + (z - C.toReal))
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (ω : Ω) (q : ℝ) (hq : 0 ≤ q)
    (u : ℕ → ℝ≥0) (n : ℕ)
    (hGrid : ∀ i : ℕ, i < n → u i ≤ u (i + 1))
    (hPre : ∀ i : ℕ, i < n →
      (u (i + 1) : ℝ≥0∞) < ruinTime X x D ω) :
    let e : ℕ → ℝ := fun i =>
      Real.exp (-(q * (u i : ℝ)))
    let cash : ℕ → ℝ := fun i =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩
          Ioc (u i : ℝ) (u (i + 1) : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω)).toReal
    let post : ℕ → ℝ := fun i =>
      V (x + X.X (u i) ω - rightLimit D (u i) ω)
    let source : ℕ → ℝ := fun i =>
      V (x + X.X (u (i + 1)) ω - rightLimit D (u i) ω) -
      V (x + X.X (u i) ω - rightLimit D (u i) ω)
    (∑ i ∈ Finset.range n, cash i) +
      e n * post n - e 0 * post 0 ≤
      (∑ i ∈ Finset.range n, e i * source i) +
      ∑ i ∈ Finset.range n, (e (i + 1) - e i) * post (i + 1) := by sorry
