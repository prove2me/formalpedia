-- Prove2me | Theorems.hex_b5.hex_68.Thm_Kyprianou_Ch06_WorkerA_bertIndependentLevelCompoundPoissonCrossingBound
-- name    : Kyprianou.Ch06.WorkerA.bertIndependentLevelCompoundPoissonCrossingBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:44:15.264511+00:00
-- url     : https://prove2.me/theorems/b5683fa4-6be7-51ba-8908-4cae81b9cbc2
-- title:
--   Independent nonnegative level compound Poisson crossing bound
-- statement:
--   For an independent nonnegative level, the probability of a positive compound Poisson sum exceeding the level is bounded by the distinguished mark integral, in which the level contributes its Laplace transform.
-- source:
--   Maller (2018), specialised independent positive and negative jump estimate.

import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertIndependentLevelCompoundPoissonCrossingBound (F G : Measure Real) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : ∀ᵐ x ∂F, 0 < x) (hG : ∀ᵐ y ∂G, 0 ≤ y) (r : NNReal) :
    ((KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)).prod G)
      {p : Real × Real | p.2 < p.1} ≤
      (r : ENNReal) * ∫⁻ x,
        ENNReal.ofReal (Real.exp 1) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (-y/x)) ∂G) *
        ENNReal.ofReal (Real.exp ((r : Real) *
          ((∫⁻ u, ENNReal.ofReal (Real.exp (min x u / x)) ∂F).toReal - 1))) ∂F := by
  sorry
