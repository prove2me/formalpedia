-- Prove2me | Theorems.hex_87.hex_ba.Thm_Kyprianou_Ch10_Exercise102Repair_positive_exponential_tail_determines_law
-- name    : Kyprianou.Ch10.Exercise102Repair.positive_exponential_tail_determines_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:07:11.022556+00:00
-- url     : https://prove2.me/theorems/87bab633-2142-5a80-818e-bb45d39168b1
-- title:
--   Positive strict tails identify the exponential law
-- statement:
--   Continuity at zero identifies the full positive support, then the strict tails determine the probability measure.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem Kyprianou.Ch10.Exercise102Repair.positive_exponential_tail_determines_law (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (l : ℝ) (hl : 0 < l)
    (h : ∀ b : ℝ, 0 < b → Q (Ioi b) = ENNReal.ofReal (Real.exp (-(l*b)))) :
    Q = expMeasure l := by sorry
