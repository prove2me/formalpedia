-- Prove2me | Theorems.hex_ae.hex_a5.Thm_Kyprianou_Ch10_Bridges_zero_scale_single_point_change
-- name    : Kyprianou.Ch10.Bridges.zero_scale_single_point_change
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:52:13.180997+00:00
-- url     : https://prove2.me/theorems/aea537a8-aeed-5604-b817-4c45d4591318
-- title:
--   Changing one point preserves the unnormalised zero-scale Laplace condition
-- statement:
--   Lebesgue measure does not charge a singleton, so a nonnegative edit at that point preserves every Laplace integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem Kyprianou.Ch10.Bridges.zero_scale_single_point_change (T : Mechanism.Parameters) (W : Time → ℝ) (hW : IsZeroScaleFunction T W)
    (a : Time) (c : ℝ) (hc : 0 ≤ c) :
    IsZeroScaleFunction T (fun y => if y = a then c else W y) := by sorry
