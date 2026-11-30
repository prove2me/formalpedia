-- Prove2me | Theorems.hex_9b.hex_6a.Thm_Kyprianou_Ch06_WorkerA_halfStableLaplaceStrictPositiveMarginals
-- name    : Kyprianou.Ch06.WorkerA.halfStableLaplaceStrictPositiveMarginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:05:55.164535+00:00
-- url     : https://prove2.me/theorems/9b6a9cad-f92c-5025-83ca-7aed78c710a7
-- title:
--   Half-stable Laplace marginals are strictly positive at positive times
-- statement:
--   A probability law with the normalised positive half-stable Laplace transform has strictly positive marginals almost surely at every strictly positive time.
-- source:
--   Kyprianou (2006), Exercise 6.1.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.halfStableLaplaceStrictPositiveMarginals {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hLap : ∀ (t : NNReal) (q : Real), 0 ≤ q →
      Integrable (fun w => Real.exp (-q * X t w)) P ∧
      (∫ w, Real.exp (-q * X t w) ∂P) =
        Real.exp (-(t : Real) * (q ^ (1/2 : Real)))) :
    ∀ t : NNReal, 0 < t → ∀ᵐ w ∂P, 0 < X t w := by
  sorry
