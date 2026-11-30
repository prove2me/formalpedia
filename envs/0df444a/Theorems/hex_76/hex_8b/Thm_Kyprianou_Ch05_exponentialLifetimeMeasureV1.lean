-- Prove2me | Theorems.hex_76.hex_8b.Thm_Kyprianou_Ch05_exponentialLifetimeMeasureV1
-- name    : Kyprianou.Ch05.exponentialLifetimeMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:36:49.939818+00:00
-- url     : https://prove2.me/theorems/768b6164-4bbe-450f-8781-9d86dd8a09c4
-- title:
--   Existence of an exponential lifetime probability measure
-- statement:
--   Push the positive-rate exponential probability measure on the reals to the nonnegative extended time space. Its strict survival tail follows by taking the complement of the exponential CDF.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), exponential killing

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.exponentialLifetimeMeasureV1
    (alpha : ℝ) (ha : 0 < alpha) :
    ∃ Q : Measure (WithTop NNReal), IsProbabilityMeasure Q ∧
      ∀ t : NNReal, Q (Ioi (t : WithTop NNReal)) =
        ENNReal.ofReal (Real.exp (-alpha*(t : ℝ))) := by sorry
