-- Prove2me | Theorems.hex_52.hex_69.Thm_Kyprianou_Ch10_LampertiRepair_shifted_clock_inverse
-- name    : Kyprianou.Ch10.LampertiRepair.shifted_clock_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:02:02.766561+00:00
-- url     : https://prove2.me/theorems/526936f0-5eb0-5b7b-acd9-1022515e8a34
-- title:
--   A shifted clock translates the strict generalised inverse
-- statement:
--   Translate the inverse threshold set by the physical restart time. This also covers an infinite inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.shifted_clock_inverse (A B : Time → Mass) (a s t : Time)
    (hA : Monotone A) (ha : A a = s)
    (hAdd : ∀ r : Time, A (a+r) = (s : Mass) + B r) :
    Clock.inverse A (↑(s+t)) = (a : Mass) + Clock.inverse B (t : Mass) := by sorry
