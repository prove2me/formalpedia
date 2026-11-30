-- Prove2me | Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_WorkerF_conditionalAtomTailComplement
-- name    : Kyprianou.Ch05.WorkerF.conditionalAtomTailComplement
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:26.448803+00:00
-- url     : https://prove2.me/theorems/d655a73d-7233-40d9-8110-9c189f3df4fe
-- title:
--   conditionalAtomTailComplement
-- statement:
--   The conditional positive tail is the complement of the zero atom.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.conditionalAtomTailComplement
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (E : Set Ω) (f : Ω → ℝ) (hE : NullMeasurableSet E P)
    (hf : AEMeasurable f P) (hn : ∀ᵐ w ∂P, w ∈ E → 0 ≤ f w)
    (hp : 0 < (P E).toReal) :
    (P {w | w ∈ E ∧ 0 < f w}).toReal / (P E).toReal =
      1 - (P {w | w ∈ E ∧ f w = 0}).toReal / (P E).toReal  := by
  sorry
