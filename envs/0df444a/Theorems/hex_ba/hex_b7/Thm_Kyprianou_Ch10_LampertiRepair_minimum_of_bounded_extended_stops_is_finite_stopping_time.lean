-- Prove2me | Theorems.hex_ba.hex_b7.Thm_Kyprianou_Ch10_LampertiRepair_minimum_of_bounded_extended_stops_is_finite_stopping_time
-- name    : Kyprianou.Ch10.LampertiRepair.minimum_of_bounded_extended_stops_is_finite_stopping_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:48:33.053656+00:00
-- url     : https://prove2.me/theorems/bab70754-12b1-5e81-894e-e13d269306f5
-- title:
--   Clamping an extended stopping time gives a bounded physical stopping time
-- statement:
--   The bounded endpoint rules out infinity, and the finite-time sublevel of the minimum is the union of the two original stopping events.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.minimum_of_bounded_extended_stops_is_finite_stopping_time {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration Time m) (a b : Ω → Mass)
    (ha : IsStoppingTime F a) (hb : IsStoppingTime F b)
    (B : Time) (hB : ∀ w, b w ≤ (B : Mass)) :
    IsStoppingTime F (fun w => ((min (a w) (b w)).toNNReal : WithTop Time)) := by sorry
