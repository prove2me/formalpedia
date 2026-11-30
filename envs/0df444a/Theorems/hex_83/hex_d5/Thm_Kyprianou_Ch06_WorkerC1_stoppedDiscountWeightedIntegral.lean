-- Prove2me | Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
-- name    : Kyprianou.Ch06.WorkerC1.stoppedDiscountWeightedIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:07:44.316718+00:00
-- url     : https://prove2.me/theorems/83d50214-b6cf-52b9-a3c4-41e35db391e4
-- title:
--   Stopped weighted integral with zero weight at infinity
-- statement:
--   For a measurable stopped event, a measurable weight of the stopping time which vanishes at infinity and a measurable function of the fresh path have the stopped weighted integral factorisation on the full event.
-- source:
--   Stopped marked product law with zero extension.

import Theorems.hex_15.hex_d1.Thm_Kyprianou_Ch06_WorkerC1_generalStoppedWeightedIntegral
import Mathlib
import Theorems.hex_ce.hex_d3.Thm_Kyprianou_Ch06_WorkerC1_generalStoppedMarkedProduct
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.stoppedDiscountWeightedIntegral
    {Omega : Type} [MeasurableSpace Omega]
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
    (hAm : MeasurableSet A)
    (f : WithTop NNReal → Real) (g : (NNReal → Real) → Real)
    (hf : Measurable f) (hg : Measurable g) (hfTop : f ⊤ = 0) :
    let Y := fun w u => X (t w + u) w - X (t w) w
    (∫ w in A, f (tau w) * g (Y w) ∂P) =
      (∫ w in A, f (tau w) ∂P) * (∫ w, g (fun u => X u w) ∂P) := by
  sorry
