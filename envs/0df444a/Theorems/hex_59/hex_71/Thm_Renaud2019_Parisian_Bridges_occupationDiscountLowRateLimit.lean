-- Prove2me | Theorems.hex_59.hex_71.Thm_Renaud2019_Parisian_Bridges_occupationDiscountLowRateLimit
-- name    : Renaud2019.Parisian.Bridges.occupationDiscountLowRateLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:50:35.047467+00:00
-- url     : https://prove2.me/theorems/597180e9-d530-5294-88ac-b0815f2a5f12
-- title:
--   Vanishing occupation killing rate
-- statement:
--   For a family of payment measures with measurable discounted integrals, exponential occupation killing converges to the un-killed discounted value as the rate decreases to zero, including infinite values.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem Renaud2019.Parisian.Bridges.occupationDiscountLowRateLimit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Ω → Measure T) (A B : Ω → T → ℝ)
    (hA : ∀ ω t, 0 ≤ A ω t)
    (hmA : ∀ ω, Measurable (A ω)) (hmB : ∀ ω, Measurable (B ω))
    (hm : ∀ (p : ℝ), AEMeasurable (fun ω =>
      ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω) P) :
    Tendsto (fun p : ℝ => ∫⁻ ω, ∫⁻ t,
      ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω ∂P)
      (𝓝[>] 0) (𝓝 (∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t)) ∂ν ω ∂P)) := by sorry
