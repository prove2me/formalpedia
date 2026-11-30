-- Prove2me | Theorems.hex_d2.hex_95.Thm_Kyprianou_Ch06_WorkerC_genuineSubordinatorIndependentLifetime
-- name    : Kyprianou.Ch06.WorkerC.genuineSubordinatorIndependentLifetime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:29:40.956373+00:00
-- url     : https://prove2.me/theorems/d295ad48-c4ba-53fc-94b5-aad29d425ce6
-- title:
--   Genuine bivariate subordinator with independent lifetime
-- statement:
--   Lift a raw law with stationary independent coordinate increments to a genuine monotone cadlag path measure, and pair this measure with an independent probability lifetime. The resulting process is a genuine bivariate subordinator with the exact raw product law and independence of lifetime.
-- source:
--   Kyprianou Chapter 6 Worker C: killed ladder representation

import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.FiniteDimensionalLaws
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A genuine path measure with stationary independent coordinate increments
can be paired with an independent lifetime without changing its process law. -/

theorem Kyprianou.Ch06.WorkerC.genuineSubordinatorIndependentLifetime (Q : Measure (NNReal → NNReal × NNReal)) [IsProbabilityMeasure Q]
    (V : Measure NNReal) [IsProbabilityMeasure V]
    (hs : ∀ s t : NNReal, Q.map (fun z => z (s+t) - z s) = Q.map (fun z => z t))
    (hi : ∀ (k : Nat) (times : Fin (k+1) → NNReal), StrictMono times →
      ∀ A : Fin k → Set (NNReal × NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, z (times i.succ) - z (times i.castSucc) ∈ A i} =
        ∏ i : Fin k, Q {z | z (times i.succ) - z (times i.castSucc) ∈ A i}) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
      Monotone (fun t => (p t).2) ∧
      ∀ t, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
    ∀ R : Measure Path, IsProbabilityMeasure R → R.map Subtype.val = Q →
      ∃ W : Measure (Path × NNReal), IsProbabilityMeasure W ∧
        IsBivariateSubordinator W (fun t z => z.1.1 t) ∧
        W.map (fun z => (z.1.1,z.2)) = Q.prod V ∧
        ∀ (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set (NNReal × NNReal))
          (B : Set NNReal), (∀ i, MeasurableSet (A i)) → MeasurableSet B →
          W {z | z.2 ∈ B ∧ ∀ i, z.1.1 (times i) ∈ A i} =
            W {z | z.2 ∈ B} * W {z | ∀ i, z.1.1 (times i) ∈ A i} := by
  sorry
