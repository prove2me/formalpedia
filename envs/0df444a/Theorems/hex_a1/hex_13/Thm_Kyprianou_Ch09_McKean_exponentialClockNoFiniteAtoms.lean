-- Prove2me | Theorems.hex_a1.hex_13.Thm_Kyprianou_Ch09_McKean_exponentialClockNoFiniteAtoms
-- name    : Kyprianou.Ch09.McKean.exponentialClockNoFiniteAtoms
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:49:09.998561+00:00
-- url     : https://prove2.me/theorems/a113e2be-fed7-50f2-b32e-f2d8e16dfdaa
-- title:
--   No finite atoms for the exponential survival law
-- statement:
--   A probability law on extended nonnegative times with the exponential survival law has zero mass at every finite point, also when its rate is zero and all mass lies at infinity.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The exponential survival law has no finite atoms. The conclusion
allows an infinite clock and so also applies when the rate is zero. -/

theorem Kyprianou.Ch09.McKean.exponentialClockNoFiniteAtoms (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M] (q : ℝ)
    (hM : ∀ s : ℝ≥0, M (Set.Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ)))) :
    ∀ s : ℝ≥0, M {(s : WithTop ℝ≥0)} = 0 := by sorry
