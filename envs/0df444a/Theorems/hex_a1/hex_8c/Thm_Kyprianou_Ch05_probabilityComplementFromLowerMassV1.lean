-- Prove2me | Theorems.hex_a1.hex_8c.Thm_Kyprianou_Ch05_probabilityComplementFromLowerMassV1
-- name    : Kyprianou.Ch05.probabilityComplementFromLowerMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:30.438324+00:00
-- url     : https://prove2.me/theorems/a18c7abf-b4d8-4c98-9203-5207b8b92807
-- title:
--   Probability bound for an event disjoint from a large null-measurable event
-- statement:
--   Probability bound for an event disjoint from a large null-measurable event
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.probabilityComplementFromLowerMassV1 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (E B : Set Omega)
    (hE : NullMeasurableSet E P) (hB : B ⊆ Eᶜ)
    (c : ENNReal) (hc : c ≤ P E) :
    (P B).toReal ≤ 1-c.toReal := by sorry
