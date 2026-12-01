-- Prove2me | Theorems.hex_d9.hex_88.Thm_Kyprianou_Ch06_WorkerC_futurePathIndepLiftV2
-- name    : Kyprianou.Ch06.WorkerC.futurePathIndepLiftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:31:32.684157+00:00
-- url     : https://prove2.me/theorems/d98883b8-c3e0-5378-b95d-2cc452f0704a
-- title:
--   Future path independence lifts to product extension on cylinders
-- statement:
--   Base future independence plus joint product law lifts to the extension on a fixed mark cylinder; isolates the future-path step for Theorem 6.7 irregular branch.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; future-path independence.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.futurePathIndepLiftV2
    {Omega OmegaExt : Type} [MeasurableSpace Omega] [MeasurableSpace OmegaExt]
    (P : MeasureTheory.Measure Omega) [MeasureTheory.IsProbabilityMeasure P]
    (Q : MeasureTheory.Measure OmegaExt) [MeasureTheory.IsProbabilityMeasure Q]
    (pi : OmegaExt → Omega) (marks : Nat → OmegaExt → NNReal)
    (X : NNReal → Omega → Real)
    (t : NNReal) (k m : Nat)
    (times : Fin k → NNReal) (A : Fin k → Set Real)
    (C : Fin m → Set NNReal) (B0 : Set Omega)
    (hB0 : MeasurableSet B0) (hC : ∀ i, MeasurableSet (C i))
    (hFut : MeasurableSet {omega : Omega | ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i})
    (hjoint : ∀ (n : Nat) (D : Fin n → Set NNReal) (B : Set Omega),
      (∀ i, MeasurableSet (D i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ ∀ i : Fin n, marks i z ∈ D i} =
        P B * ∏ i : Fin n, Q {z | marks i z ∈ D i})
    (hbase : P {omega | omega ∈ B0 ∧ ∀ i : Fin k, X (t + times i) omega - X t omega ∈ A i} =
      P B0 * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    Q {z | pi z ∈ B0 ∧ (∀ i : Fin m, marks i z ∈ C i) ∧
        ∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i} =
      Q {z | pi z ∈ B0 ∧ ∀ i : Fin m, marks i z ∈ C i} *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i} := by sorry
