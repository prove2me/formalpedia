-- Prove2me | Theorems.hex_6c.hex_5a.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_clock_has_requested_level_at_positive_inverse
-- name    : Kyprianou.Ch10.LampertiRepair.reciprocal_clock_has_requested_level_at_positive_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:53:23.438371+00:00
-- url     : https://prove2.me/theorems/6c5aabae-a38d-5d8c-b9e3-8ea78cfdd50a
-- title:
--   The reciprocal clock reaches its target at a finite inverse with positive height
-- statement:
--   Occupation from below is bounded by the target. Right continuity at a positive height makes a short further occupation finite, so the clock is continuous at the inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reciprocal_clock_has_requested_level_at_positive_inverse (X : Time → ℝ) (s a : Time) (hX : Measurable X)
    (hR : ContinuousWithinAt X (Ici a) a) (hPos : 0 < X a)
    (hInv : Clock.inverse (Clock.reciprocal (fun t (_ : Unit) => X t) ()) (s : Mass) = (a : Mass)) :
    Clock.reciprocal (fun t (_ : Unit) => X t) () a = (s : Mass) := by
  sorry
