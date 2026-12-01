-- Prove2me | Theorems.hex_77.hex_30.Thm_Kyprianou_Ch06_WorkerC_stratumSuffixIndepV2
-- name    : Kyprianou.Ch06.WorkerC.stratumSuffixIndepV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:23:39.032835+00:00
-- url     : https://prove2.me/theorems/77304d53-3507-5b98-b9a0-1b0dab7d40d8
-- title:
--   Suffix independence on count strata from a product law
-- statement:
--   On a count stratum the mark suffix is independent of the stratum with small-index product marginals; follows from a joint product law by Fin append splitting.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; progressive revelation.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.stratumSuffixIndepV2
    {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (Q : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure Q]
    (P : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure P]
    (base : Ω → X) (M : Nat → Ω → NNReal)
    (hjoint : ∀ (n : Nat) (C : Fin n → Set NNReal) (B : Set X),
      (∀ i, MeasurableSet (C i)) → MeasurableSet B →
      Q {z | base z ∈ B ∧ ∀ i : Fin n, M (i : Nat) z ∈ C i}
        = P B * ∏ i : Fin n, Q {z | M (i : Nat) z ∈ C i})
    (hmarg : ∀ l1 l2 : Nat, ∀ S : Set NNReal, MeasurableSet S →
      Q {z | M l1 z ∈ S} = Q {z | M l2 z ∈ S})
    (j k : Nat) (B : Set X) (Ahead : Fin (j + 1) → Set NNReal) (A : Fin k → Set NNReal)
    (hB : MeasurableSet B) (hAhead : ∀ i, MeasurableSet (Ahead i))
    (hA : ∀ i, MeasurableSet (A i)) :
    Q {z | base z ∈ B ∧ (∀ i : Fin (j + 1), M (i : Nat) z ∈ Ahead i)
        ∧ (∀ i : Fin k, M (j + 1 + (i : Nat)) z ∈ A i)}
    = Q {z | base z ∈ B ∧ ∀ i : Fin (j + 1), M (i : Nat) z ∈ Ahead i}
      * ∏ i : Fin k, Q {z | M (i : Nat) z ∈ A i} := by sorry
