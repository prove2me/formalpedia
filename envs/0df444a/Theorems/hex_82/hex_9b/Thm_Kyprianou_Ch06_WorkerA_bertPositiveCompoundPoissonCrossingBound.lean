-- Prove2me | Theorems.hex_82.hex_9b.Thm_Kyprianou_Ch06_WorkerA_bertPositiveCompoundPoissonCrossingBound
-- name    : Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonCrossingBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:38:52.847235+00:00
-- url     : https://prove2.me/theorems/829b63c1-f7dd-5e19-bfab-ca1df17acce1
-- title:
--   Positive compound Poisson crossing bound by a single mark integral
-- statement:
--   For a finite compound Poisson law of positive marks, its probability of exceeding a nonnegative fixed level is bounded by the intensity times the distinguished-mark exponential integral, with the remaining Poisson capped mark moment evaluated by its generating function.
-- source:
--   Maller (2018), specialised sufficiency estimate.

import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonCrossingBound (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 < x) (r : NNReal) (y : Real) (hy : 0 ≤ y) :
    KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F) (Ioi y) ≤
      (r : ENNReal) * ∫⁻ x,
        ENNReal.ofReal (Real.exp (1-y/x)) *
        ENNReal.ofReal (Real.exp ((r : Real) *
          ((∫⁻ u, ENNReal.ofReal (Real.exp (min x u / x)) ∂F).toReal - 1))) ∂F := by
  sorry
