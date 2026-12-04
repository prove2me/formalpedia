-- Prove2me | Theorems.hex_5b.hex_e3.Thm_removePositiveExponentialDiscountByMonotoneLIntegralV1
-- name    : removePositiveExponentialDiscountByMonotoneLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:31:04.415956+00:00
-- url     : https://prove2.me/theorems/5be343f6-c52f-5ab4-aada-2a8454f44ba6
-- title:
--   Remove a decreasing exponential discount by monotone integration
-- statement:
--   For any nonnegative measurable payoff and nonnegative measurable time coordinate, the undiscounted extended nonnegative integral equals the supremum of exponentially discounted integrals along any decreasing sequence of nonnegative discounts tending to zero. The payoff and the measure need not be finite.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem removePositiveExponentialDiscountByMonotoneLIntegralV1
    {E : Type} [MeasurableSpace E] (M : Measure E) (f : E → ENNReal)
    (hf : Measurable f) (T : E → ℝ) (hT : Measurable T) (hT₀ : ∀ z, 0 ≤ T z)
    (q : Nat → ℝ) (hq : ∀ n, 0 ≤ q n) (hMono : Antitone q)
    (hZero : Tendsto q atTop (𝓝 0)) :
    (⨆ n, ∫⁻ z, ENNReal.ofReal (Real.exp (-q n * T z)) * f z ∂M) =
      ∫⁻ z, f z ∂M := by sorry
