-- Prove2me | Theorems.hex_a0.hex_f5.Thm_Kyprianou_Ch10_Exercise102Repair_independent_exponential_rectangle_reward
-- name    : Kyprianou.Ch10.Exercise102Repair.independent_exponential_rectangle_reward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:07:42.107587+00:00
-- url     : https://prove2.me/theorems/a0f56286-b1ea-593d-9d17-772285a7287c
-- title:
--   The independent exponential rectangle integrates a killed reward
-- statement:
--   Use the joint product law and the exponential density; the two boundary points have Lebesgue measure zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.independent_exponential_rectangle_reward {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M D : Ω → ℝ)
    (hM : Measurable M) (hD : Measurable D) (hI : IndepFun M D P)
    (l : ℝ) (hl : 0 < l) (hLaw : P.map M = expMeasure l)
    (x : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w, {w | M w < x}.indicator (fun w => g (x+D w-M w)) w ∂P) =
      ∫⁻ b in Ioc (0 : ℝ) x, (ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-(l*b)))) *
        (∫⁻ d, g (x+d-b) ∂P.map D) ∂volume := by sorry
