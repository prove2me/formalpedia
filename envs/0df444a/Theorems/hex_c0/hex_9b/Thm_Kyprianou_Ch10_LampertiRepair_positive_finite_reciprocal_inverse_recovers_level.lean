-- Prove2me | Theorems.hex_c0.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_positive_finite_reciprocal_inverse_recovers_level
-- name    : Kyprianou.Ch10.LampertiRepair.positive_finite_reciprocal_inverse_recovers_level
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:27:01.952933+00:00
-- url     : https://prove2.me/theorems/c09be1f0-81dc-5aff-a46b-a8050b9782e5
-- title:
--   The reciprocal inverse at a finite positive height attains its requested level
-- statement:
--   Extend the finite budget a little further, get continuity at the inverse, and use the exact finite-inverse level identity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.positive_finite_reciprocal_inverse_recovers_level
    (X : Time → ℝ) (hX : Measurable X) (b u : Time)
    (hR : ContinuousWithinAt X (Ici b) b) (hPos : 0 < X b)
    (hFin : Clock.reciprocal (fun t (_ : Unit) => X t) () b ≠ ⊤)
    (hInv : Clock.inverse (Clock.reciprocal (fun t (_ : Unit) => X t) ()) (u : Mass) = (b : Mass)) :
    Clock.reciprocal (fun t (_ : Unit) => X t) () b = (u : Mass) := by sorry
