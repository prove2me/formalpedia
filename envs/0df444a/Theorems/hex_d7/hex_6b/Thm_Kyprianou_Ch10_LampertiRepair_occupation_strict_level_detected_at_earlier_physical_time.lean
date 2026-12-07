-- Prove2me | Theorems.hex_d7.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_occupation_strict_level_detected_at_earlier_physical_time
-- name    : Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:58:10.898577+00:00
-- url     : https://prove2.me/theorems/d76b57c7-b2c2-54ed-9515-37ee61131b76
-- title:
--   Every strict occupation level below a finite-time clock is already exceeded earlier
-- statement:
--   Exhaust the half-open occupation interval by rational prefixes. Lebesgue measure ignores its endpoint, so some earlier prefix carries strictly more than the tested level.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (u : Mass) (t : Time)
    (hu : u < Clock.occupation Y w t) :
    ∃ s : Time, s < t ∧ u < Clock.occupation Y w s := by sorry
