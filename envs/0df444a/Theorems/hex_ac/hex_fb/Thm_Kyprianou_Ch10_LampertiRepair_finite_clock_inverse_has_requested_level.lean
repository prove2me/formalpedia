-- Prove2me | Theorems.hex_ac.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_finite_clock_inverse_has_requested_level
-- name    : Kyprianou.Ch10.LampertiRepair.finite_clock_inverse_has_requested_level
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:28:06.926411+00:00
-- url     : https://prove2.me/theorems/acfbb7a1-d675-57b0-8ad6-b194e966b518
-- title:
--   A continuous clock reaches the requested level at its finite inverse
-- statement:
--   Compare both sides of the physical inverse using the threshold definition and continuity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_clock_inverse_has_requested_level (A : Time → Mass) (u : Mass) (a : Time)
    (hM : Monotone A) (h0 : A 0 ≤ u)
    (hI : Clock.inverse A u = (a : Mass)) (hC : ContinuousAt A a) :
    A a = u := by sorry
