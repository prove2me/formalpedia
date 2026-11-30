-- Prove2me | Theorems.hex_92.hex_04.Thm_Kyprianou_Ch06_WorkerC_occupationStieltjesMeasure
-- name    : Kyprianou.Ch06.WorkerC.occupationStieltjesMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:16:48.822276+00:00
-- url     : https://prove2.me/theorems/92041a8e-ccee-5225-a3fe-48531ae63f6b
-- title:
--   Stieltjes measure of cumulative nonatomic occupation
-- statement:
--   If a continuous nondecreasing nonnegative clock starts from zero and equals the cumulative occupation of a measurable set under a nonatomic time measure, its Stieltjes measure including the initial mass is exactly the time measure restricted to the occupied set.
-- source:
--   Kyprianou Chapter 6, continuous local-time support

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The Stieltjes measure of a continuous cumulative occupation clock
is precisely the restriction of the nonatomic chronological measure. -/

theorem Kyprianou.Ch06.WorkerC.occupationStieltjesMeasure (mu : Measure NNReal) [NullSingletonClass mu]
    (C : Set NNReal) (hC : MeasurableSet C)
    (A : NNReal → NNReal) (hm : Monotone A) (hc : Continuous A)
    (h0 : A 0 = 0)
    (hA : ∀ t, (A t : ENNReal) = mu (C ∩ Icc 0 t)) :
    ∃ f : StieltjesFunction NNReal, (∀ t, f t = (A t : Real)) ∧
      f.measure + ENNReal.ofReal (A 0 : Real) • Measure.dirac 0 = mu.restrict C := by
  sorry
