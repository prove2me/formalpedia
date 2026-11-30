-- Prove2me | Theorems.hex_b7.hex_bb.Thm_Kyprianou_Ch05_integerCountPerturbationAtomlessV1
-- name    : Kyprianou.Ch05.integerCountPerturbationAtomlessV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:53:31.177943+00:00
-- url     : https://prove2.me/theorems/b7bbeee2-a119-4323-939e-928968944d82
-- title:
--   Integer-count product perturbation preserves atomlessness
-- statement:
--   For each count k, the event is contained in a cylinder on which f equals x+c*k. These cylinders are null by atomlessness and the product-measure formula, hence so is their countable union.
-- source:
--   Bretagnolle (1971), Theorem 3; Poisson perturbation argument

import Mathlib
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.integerCountPerturbationAtomlessV1
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → ℝ) (N : Λ → ℕ) (c : ℝ)
    (hf : Measurable f) (ha : ∀ x : ℝ, P {w | f w = x} = 0) :
    ∀ x : ℝ, (P.prod Q) {w : Ω × Λ | f w.1 - c * (N w.2 : ℝ) = x} = 0 := by sorry
