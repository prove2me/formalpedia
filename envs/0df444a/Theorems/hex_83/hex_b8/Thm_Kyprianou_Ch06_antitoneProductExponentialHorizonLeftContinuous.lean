-- Prove2me | Theorems.hex_83.hex_b8.Thm_Kyprianou_Ch06_antitoneProductExponentialHorizonLeftContinuous
-- name    : Kyprianou.Ch06.antitoneProductExponentialHorizonLeftContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:06:22.484483+00:00
-- url     : https://prove2.me/theorems/83b8fd9f-e062-5e65-abb7-e023939b1359
-- title:
--   Antitone measurable process is left-continuous at an independent exponential horizon
-- statement:
--   An almost surely antitone jointly measurable real process is left-continuous almost surely at the positive independent exponential observation time.
-- source:
--   Kyprianou (2006), Chapter 6, exponential observation; countability of monotone discontinuities.

import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem antitoneProductExponentialHorizonLeftContinuous {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (R : Omega × NNReal → ℝ) (hR : Measurable R)
    (hAnti : ∀ᵐ w ∂P, Antitone (fun t => R (w,t)))
    (p : ℝ) (hp : 0 < p) :
    ∀ᵐ z : Omega × ℝ ∂P.prod (expMeasure p),
      0 < z.2.toNNReal ∧
      ContinuousWithinAt (fun t => R (z.1,t)) (Iio z.2.toNNReal) z.2.toNNReal := by
  sorry
end Kyprianou.Ch06
