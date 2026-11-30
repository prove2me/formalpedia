-- Prove2me | Theorems.hex_ce.hex_d3.Thm_Kyprianou_Ch06_WorkerC1_generalStoppedMarkedProduct
-- name    : Kyprianou.Ch06.WorkerC1.generalStoppedMarkedProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:51:45.286452+00:00
-- url     : https://prove2.me/theorems/ced3c9b6-3061-5d14-8217-ed6ed3b46d8b
-- title:
--   General filtration stopped mark and fresh Lévy path product law
-- statement:
--   For any filtration satisfying the Lévy independent increments assumptions, a measurable stopped mark and the fresh Lévy path have the product law on any stopped event restricted to finite stopping times.
-- source:
--   General stopped path law and rectangle uniqueness, adapted from Chapter 5 stopped marked product.

import Mathlib
import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.generalStoppedMarkedProduct
    {Omega B : Type} [MeasurableSpace Omega] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (E : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] E →
      P {w | w ∈ E ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P E * P {w | ∀ i, X (times i) w ∈ A i})
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (t : Omega → NNReal) (ht : ∀ w, tau w ≠ ⊤ → tau w = (t w : WithTop NNReal))
    (A : Set Omega) (hA : ∀ s : NNReal, MeasurableSet[F s]
      (A ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (I : Omega → B) (hI : Measurable I)
    (hStopped : ∀ C : Set B, MeasurableSet C → ∀ s : NNReal,
      MeasurableSet[F s] (I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)})) :
    let D := A ∩ {w | tau w ≠ ⊤}
    let Y := fun w u => X (t w + u) w - X (t w) w
    Measure.map (fun w => (I w,Y w)) (P.restrict D) =
      (Measure.map I (P.restrict D)).prod (Measure.map (fun w u => X u w) P) := by
  sorry
