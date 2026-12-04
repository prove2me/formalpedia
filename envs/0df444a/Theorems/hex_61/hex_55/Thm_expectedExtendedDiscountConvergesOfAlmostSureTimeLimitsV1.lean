-- Prove2me | Theorems.hex_61.hex_55.Thm_expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
-- name    : expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:30:12.302823+00:00
-- url     : https://prove2.me/theorems/61554ba8-be38-5e27-b12b-5eda44d1e5c0
-- title:
--   Bounded rate-one discounts converge under almost-sure stopped-time convergence
-- statement:
--   The rate-one exponential discount on the extended nonnegative time line, defined to be zero at infinite time, is continuous and bounded by one. Therefore its expected value converges when measurable times converge almost surely.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.12: proof of the resolvent criterion.

import Mathlib
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ → Ω → WithTop NNReal) (U : Ω → WithTop NNReal)
    (hT : ∀ n, Measurable (T n))
    (hL : ∀ᵐ w ∂P, Tendsto (fun n => T n w) atTop (𝓝 (U w))) :
    let k := fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
      else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    Tendsto (fun n => ∫⁻ w, k (T n w) ∂P) atTop (𝓝 (∫⁻ w, k (U w) ∂P)) := by sorry
