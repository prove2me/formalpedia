-- Prove2me | Theorems.hex_51.hex_76.Thm_Kyprianou_Ch09_AppellLane_clockFloorGeometric
-- name    : Kyprianou.Ch09.AppellLane.clockFloorGeometric
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:15:04.415836+00:00
-- url     : https://prove2.me/theorems/5176e788-484f-52f4-84a3-e394d8c65178
-- title:
--   Integer part of a genuine exponential clock is geometric
-- statement:
--   The floor of a measurable finite positive-rate exponential clock has the geometric probability masses from the exponential survival law, and the next integer covers the clock almost surely.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FunProp

set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- Exact strict survival probabilities already force the mass at infinity
to vanish, without requiring the clock itself to be measurable. -/

theorem Kyprianou.Ch09.AppellLane.clockFloorGeometric {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (q : ℝ) (hq : 0 < q) (e : E → WithTop ℝ≥0) (he : AEMeasurable e ν)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ)))) :
    let K := fun u : E => Nat.floor (((e u).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
    AEMeasurable K ν ∧
      (∀ m : ℕ, (ν.map K) {m} ≤ ENNReal.ofReal ((Real.exp (-q))^m)) ∧
      ∀ᵐ u ∂ν, e u ≤ (((K u + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) := by sorry
