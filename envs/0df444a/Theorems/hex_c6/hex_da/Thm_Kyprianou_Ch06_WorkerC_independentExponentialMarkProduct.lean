-- Prove2me | Theorems.hex_c6.hex_da.Thm_Kyprianou_Ch06_WorkerC_independentExponentialMarkProduct
-- name    : Kyprianou.Ch06.WorkerC.independentExponentialMarkProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:59:40.462525+00:00
-- url     : https://prove2.me/theorems/c6dad0a8-0ce1-5c7d-8b3b-8caec413aaa2
-- title:
--   Independent exponential marks on a product extension
-- statement:
--   Extend a probability space by a sequence of iid exponential marks, independent of every original measurable event, with the canonical coordinate projection.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii), exponential mark construction.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.independentExponentialMarkProduct {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (lambda : Real) (hl : 0 < lambda) :
    ∃ Q : Measure (Omega × (Nat → NNReal)), IsProbabilityMeasure Q ∧
      Measure.map Prod.fst Q = P ∧
      (∀ i : Nat, ∀ t : NNReal, Q {z | t < z.2 i} =
        ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧
      (∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
        Q {z | ∀ i : Fin k, z.2 i ∈ A i} =
          ∏ i : Fin k, Q {z | z.2 i ∈ A i}) ∧
      (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        Q {z | z.1 ∈ B ∧ ∀ i : Fin k, z.2 i ∈ A i} =
          P B * Q {z | ∀ i : Fin k, z.2 i ∈ A i}) := by
  sorry
