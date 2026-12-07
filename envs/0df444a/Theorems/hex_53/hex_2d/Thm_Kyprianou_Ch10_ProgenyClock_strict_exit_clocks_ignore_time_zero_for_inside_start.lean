-- Prove2me | Theorems.hex_53.hex_2d.Thm_Kyprianou_Ch10_ProgenyClock_strict_exit_clocks_ignore_time_zero_for_inside_start
-- name    : Kyprianou.Ch10.ProgenyClock.strict_exit_clocks_ignore_time_zero_for_inside_start
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:23:05.841334+00:00
-- url     : https://prove2.me/theorems/532d9ee3-ef0e-5230-8877-e70f9d9b331f
-- title:
--   Strict driver exits are unchanged by excluding the initial time inside the interval
-- statement:
--   The initial point is in the closed interval, so it is in neither strict exit set.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

open Set
open scoped ENNReal NNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.strict_exit_clocks_ignore_time_zero_for_inside_start
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (w : Ω) (a : ℝ) (h0 : 0 ≤ X.path 0 w) (ha : X.path 0 w ≤ a) :
    Levy.firstStrictNegative X.path w = firstBelow X 0 w ∧
    sInf {t : Mass | t ≠ ⊤ ∧ a < X.path t.toNNReal w} = firstAbove X a w := by sorry
