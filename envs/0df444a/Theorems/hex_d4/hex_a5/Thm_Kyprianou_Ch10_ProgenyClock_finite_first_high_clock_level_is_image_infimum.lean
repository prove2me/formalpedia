-- Prove2me | Theorems.hex_d4.hex_a5.Thm_Kyprianou_Ch10_ProgenyClock_finite_first_high_clock_level_is_image_infimum
-- name    : Kyprianou.Ch10.ProgenyClock.finite_first_high_clock_level_is_image_infimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:20:58.051582+00:00
-- url     : https://prove2.me/theorems/d4a5e182-d903-5d32-9276-ee6614cc9f45
-- title:
--   The first high time maps to the infimum of clock values
-- statement:
--   Monotonicity gives the lower bound. Witnesses to the physical infimum approach it on the right, where the clock is continuous.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.ProgenyClock.finite_first_high_clock_level_is_image_infimum
    (A : Time → Mass) (S : Set Time) (τ : Time)
    (hτ : sInf ((fun s : Time => (s : Mass)) '' S) = (τ : Mass))
    (hA : Monotone A) (hR : ContinuousWithinAt A (Ici τ) τ) :
    sInf (A '' S) = A τ := by sorry
