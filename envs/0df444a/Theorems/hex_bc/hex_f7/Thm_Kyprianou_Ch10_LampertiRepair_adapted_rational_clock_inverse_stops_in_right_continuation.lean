-- Prove2me | Theorems.hex_bc.hex_f7.Thm_Kyprianou_Ch10_LampertiRepair_adapted_rational_clock_inverse_stops_in_right_continuation
-- name    : Kyprianou.Ch10.LampertiRepair.adapted_rational_clock_inverse_stops_in_right_continuation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:47:43.848495+00:00
-- url     : https://prove2.me/theorems/bcf77e3b-952c-58a2-bf37-374613ef857e
-- title:
--   An adapted clock has ordered stopping inverses in the right continuation
-- statement:
--   Countably many rational observations detect strict sublevels in the original filtration. On any nondecreasing path the rational infimum equals the genuine clock inverse, including infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.adapted_rational_clock_inverse_stops_in_right_continuation
    {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration Time m)
    (A : Time → Ω → Mass) (hA : ∀ t, Measurable[F t] (A t)) :
    ∃ theta : Mass → Ω → Mass,
      (∀ u, IsStoppingTime F.rightCont (fun w => theta u w)) ∧
      (∀ w, Monotone (fun u => theta u w)) ∧
      (∀ w, Monotone (fun t => A t w) → ∀ u, theta u w = Clock.inverse (fun t => A t w) u) := by sorry
