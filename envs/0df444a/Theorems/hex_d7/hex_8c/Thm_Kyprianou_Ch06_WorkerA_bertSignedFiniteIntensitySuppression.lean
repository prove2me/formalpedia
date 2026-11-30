-- Prove2me | Theorems.hex_d7.hex_8c.Thm_Kyprianou_Ch06_WorkerA_bertSignedFiniteIntensitySuppression
-- name    : Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensitySuppression
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:13:41.129563+00:00
-- url     : https://prove2.me/theorems/d78c13bc-e8fc-554d-9a41-4455f3e9a2f0
-- title:
--   Signed finite-intensity exponential suppression by capped moments
-- statement:
--   A comparison of the positive and negative intensity capped moments bounds the positive crossing probability by an exponentially suppressed integral over positive marks.
-- source:
--   Bertoin regularity criterion, sufficiency via finite compound Poisson approximation.

import Theorems.hex_b5.hex_68.Thm_Kyprianou_Ch06_WorkerA_bertIndependentLevelCompoundPoissonCrossingBound
import Theorems.hex_a5.hex_4a.Thm_Kyprianou_Ch06_WorkerA_bertIntegratedMarkExponentialChords
import Theorems.hex_59.hex_88.Thm_Kyprianou_Ch06_WorkerA_bertNonnegativeCompoundPoissonLaplace
import Theorems.hex_2b.hex_cd.Thm_Kyprianou_Ch06_WorkerA_bertSignedCompoundPoissonIndependentLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensitySuppression (F G : Measure Real) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : ∀ᵐ x ∂F, 0 < x) (hG : ∀ᵐ x ∂G, 0 ≤ x)
    (r s : NNReal) (B : Real → Real)
    (hB : ∀ᵐ x ∂F,
      (r : Real) * (Real.exp 1 - 1) *
        (∫⁻ u, ENNReal.ofReal (min x u) ∂F).toReal -
      (s : Real) * (1 - Real.exp (-1)) *
        (∫⁻ u, ENNReal.ofReal (min x u) ∂G).toReal ≤ -B x * x) :
    KSATSingleFlip.Connect.compoundPoisson
      ((r : ENNReal) • F + ((s : ENNReal) • G).map (fun x : Real => -x))
      (Ioi 0) ≤
      (r : ENNReal) * ∫⁻ x, ENNReal.ofReal (Real.exp 1 * Real.exp (-B x)) ∂F := by
  sorry
