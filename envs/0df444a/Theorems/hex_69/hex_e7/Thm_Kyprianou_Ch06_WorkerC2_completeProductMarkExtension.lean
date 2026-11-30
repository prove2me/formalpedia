-- Prove2me | Theorems.hex_69.hex_e7.Thm_Kyprianou_Ch06_WorkerC2_completeProductMarkExtension
-- name    : Kyprianou.Ch06.WorkerC2.completeProductMarkExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:16:05.715105+00:00
-- url     : https://prove2.me/theorems/69e73a48-daa8-5bc2-9533-97d73866ec7b
-- title:
--   Completed independent exponential product extension with original projection
-- statement:
--   For any probability space and any positive rate, there exists a complete probability extension with measurable measure-preserving projection and measurable independent exponential marks of that rate, independent of every original measurable event in all finite cylinders.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii), formula (6.5).

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Theorems.hex_c6.hex_da.Thm_Kyprianou_Ch06_WorkerC_independentExponentialMarkProduct
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.completeProductMarkExtension {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (lambda : Real) (hl : 0 < lambda) :
    ∃ (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt),
      letI : MeasurableSpace OmegaExt := mExt
      ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
        (marks : Nat → OmegaExt → NNReal),
        IsProbabilityMeasure Q ∧ Q.IsComplete ∧ Measurable pi ∧ Measure.map pi Q = P ∧
        (∀ i, Measurable (marks i)) ∧
        (∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
          ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
          Q {z | ∀ i : Fin k, marks i z ∈ A i} =
            ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
          (∀ i, MeasurableSet (A i)) → MeasurableSet B →
          Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
            P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) := by
  sorry
