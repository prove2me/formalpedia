-- Prove2me | Theorems.hex_7e.hex_f0.Thm_Mata2024_Bridges_exponentialDiscountedKernel
-- name    : Mata2024.Bridges.exponentialDiscountedKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:30:27.110023+00:00
-- url     : https://prove2.me/theorems/7ef09f46-f58a-554a-a44d-4939f0004565
-- title:
--   Time-integral representation of a discounted exponential clock
-- statement:
--   Time-integral representation of a discounted exponential clock. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.exponentialDiscountedKernel (q r : ℝ) (hr : 0 < r) (g : ℝ≥0 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-q*t))*g t.toNNReal ∂expMeasure r) =
      ENNReal.ofReal r*(∫⁻ t in Ici (0:ℝ),ENNReal.ofReal (Real.exp (-(q+r)*t))*g t.toNNReal) := by sorry
