-- Prove2me | Theorems.hex_c3.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_forward_inverse_cannot_pass_strict_negative
-- name    : Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:42:31.361512+00:00
-- url     : https://prove2.me/theorems/c336b2eb-5630-5360-9999-994bf0eadc3d
-- title:
--   The reciprocal inverse never passes the first strict negative entry
-- statement:
--   A negative interval immediately makes the reciprocal occupation infinite, placing every finite population-time inverse at or before strict passage.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative (f : Time → ℝ)
    (hR : ∀ s, ContinuousWithinAt f (Ici s) s) (u : Time) :
    Clock.inverse (Clock.reciprocal (fun s (_ : Unit) => f s) ()) (u : Mass) ≤
      Levy.firstStrictNegative (fun s (_ : Unit) => f s) () := by sorry
