-- Prove2me | Theorems.hex_d1.hex_03.Thm_Kyprianou_Ch06_WorkerA_bertPositiveCompoundPoissonLargeMarkLower
-- name    : Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonLargeMarkLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:01:17.870836+00:00
-- url     : https://prove2.me/theorems/d103b8a1-b777-4569-9048-c107cd9308d2
-- title:
--   Large-mark lower bound for a positive compound Poisson sum
-- statement:
--   For iid nonnegative marks, the compound Poisson sum exceeds a closed threshold with probability at least one minus the exponential of minus the intensity of marks above that threshold.
-- source:
--   Bertoin regularity criterion, compound Poisson approximation lower bound.

import Theorems.hex_26.hex_41.Thm_Kyprianou_Ch06_WorkerA_bertCompoundPoissonIIDMixture
import Theorems.hex_23.hex_6d.Thm_Kyprianou_Ch06_WorkerA_bertPoissonGeometricNonnegativeSeries
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Real
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonLargeMarkLower (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 ≤ x) (r : NNReal) (a : Real) :
    1 - Real.exp (-(r : Real) * (F.real (Ici a))) ≤
      (KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)).real (Ici a) := by
  sorry
