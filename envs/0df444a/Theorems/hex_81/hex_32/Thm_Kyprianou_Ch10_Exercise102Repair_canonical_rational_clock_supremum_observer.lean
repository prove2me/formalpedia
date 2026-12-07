-- Prove2me | Theorems.hex_81.hex_32.Thm_Kyprianou_Ch10_Exercise102Repair_canonical_rational_clock_supremum_observer
-- name    : Kyprianou.Ch10.Exercise102Repair.canonical_rational_clock_supremum_observer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:07:42.428118+00:00
-- url     : https://prove2.me/theorems/81321868-13fd-5d7a-b8e6-ad057c532080
-- title:
--   A jointly measurable clock supremum observes any right-continuous path
-- statement:
--   Take countably many rational path coordinates before the clock. Right continuity recovers every eligible real-time value.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.canonical_rational_clock_supremum_observer :
    ∃ G : ℝ × ((ℝ≥0 → ℝ) × ℝ≥0∞) → ℝ≥0∞, Measurable G ∧
      ∀ (x : ℝ) (f : ℝ≥0 → ℝ) (e : ℝ≥0∞),
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      G (x,f,e) =
        sSup ((fun t : ℝ≥0 => (Real.toNNReal (f t-x) : ℝ≥0∞)) '' {t | (t : ℝ≥0∞) < e}) := by sorry
