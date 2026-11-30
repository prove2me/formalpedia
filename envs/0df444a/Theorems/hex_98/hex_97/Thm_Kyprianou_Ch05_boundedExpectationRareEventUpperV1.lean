-- Prove2me | Theorems.hex_98.hex_97.Thm_Kyprianou_Ch05_boundedExpectationRareEventUpperV1
-- name    : Kyprianou.Ch05.boundedExpectationRareEventUpperV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:13:33.248106+00:00
-- url     : https://prove2.me/theorems/98975bc4-723a-4283-8f79-2edc8d834869
-- title:
--   Bounded nonnegative expectation controlled by a rare bad event
-- statement:
--   Bounded nonnegative expectation controlled by a rare bad event
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.boundedExpectationRareEventUpperV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → Real) (hf : AEMeasurable f P)
    (B : Set Ω) (hB : NullMeasurableSet B P) (c : Real) (hc : 0 ≤ c)
    (h01 : ∀ᵐ w ∂P, 0 ≤ f w ∧ f w ≤ 1)
    (hgood : ∀ᵐ w ∂P, w ∉ B → f w ≤ c) :
    (∫ w, f w ∂P) ≤ (P B).toReal+c := by sorry
