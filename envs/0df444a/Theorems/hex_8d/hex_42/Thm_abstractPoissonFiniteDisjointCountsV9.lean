-- Prove2me | Theorems.hex_8d.hex_42.Thm_abstractPoissonFiniteDisjointCountsV9
-- name    : abstractPoissonFiniteDisjointCountsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:49:15.690732+00:00
-- url     : https://prove2.me/theorems/8d42405e-2aba-5927-99c8-e03685656bc6
-- title:
--   Counts of finitely many disjoint regions have the product Poisson law
-- statement:
--   Evaluating an abstract Poisson random measure on finitely many pairwise disjoint regions of finite intensity gives the product of their Poisson point probabilities. This form supplies actual Nat-counted time and mark rectangles for the finite-rate killing process.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false

theorem abstractPoissonFiniteDisjointCountsV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E) (N : Ω → Measure E)
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m N)
    (k : Nat) (A : Fin k → Set E) (c : Fin k → Nat)
    (hA : ∀ i, MeasurableSet (A i)) (hF : ∀ i, m (A i) < ⊤)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    P {w | ∀ i, N w (A i) = (c i : ENNReal)} =
      ∏ i, poissonMeasure (m (A i)).toNNReal {c i} := by sorry
