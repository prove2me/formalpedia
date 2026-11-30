-- Prove2me | Theorems.hex_aa.hex_e7.Thm_Kyprianou_Ch06_WorkerA_bertPositiveCompoundPoissonCappedUpper
-- name    : Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonCappedUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:05:03.403452+00:00
-- url     : https://prove2.me/theorems/aae7c504-81e7-44ef-a89a-995162f05be4
-- title:
--   Capped-moment upper bound for a positive compound Poisson sum
-- statement:
--   The probability that a nonnegative compound Poisson sum reaches a positive threshold, multiplied by that threshold, is at most the intensity integral of the capped marks.
-- source:
--   Bertoin regularity criterion, negative-jump cutoff estimate.

import Theorems.hex_26.hex_41.Thm_Kyprianou_Ch06_WorkerA_bertCompoundPoissonIIDMixture
import Theorems.hex_66.hex_d2.Thm_Kyprianou_Ch06_WorkerA_bertPoissonDistinguishedMarkCountShift
import Theorems.hex_23.hex_6d.Thm_Kyprianou_Ch06_WorkerA_bertPoissonGeometricNonnegativeSeries
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonCappedUpper (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 ≤ x) (r : NNReal) (a : Real) (ha : 0 < a) :
    ENNReal.ofReal a * (KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)) (Ici a) ≤
      (r : ENNReal) * ∫⁻ u, ENNReal.ofReal (min a u) ∂F := by
  sorry
