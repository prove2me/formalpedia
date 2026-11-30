-- Prove2me | Theorems.hex_57.hex_b5.Thm_Kyprianou_Ch05_WorkerF_normalizedPushforwardProbability
-- name    : Kyprianou.Ch05.WorkerF.normalizedPushforwardProbability
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:53:34.788211+00:00
-- url     : https://prove2.me/theorems/57b5bb6c-49f1-4b20-b820-8e60500829e1
-- title:
--   normalizedPushforwardProbability
-- statement:
--   Normalising a nonzero finite restriction and mapping an a.e. measurable variable gives a probability measure.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.normalizedPushforwardProbability
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (f : Ω → ℝ)
    (hf : AEMeasurable f (P.restrict E))
    (h0 : P E ≠ 0) (ht : P E ≠ ⊤) :
    IsProbabilityMeasure ((P E)⁻¹ • Measure.map f (P.restrict E))  := by
  sorry
