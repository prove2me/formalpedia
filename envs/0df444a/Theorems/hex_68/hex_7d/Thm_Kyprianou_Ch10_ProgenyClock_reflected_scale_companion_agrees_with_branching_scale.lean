-- Prove2me | Theorems.hex_68.hex_7d.Thm_Kyprianou_Ch10_ProgenyClock_reflected_scale_companion_agrees_with_branching_scale
-- name    : Kyprianou.Ch10.ProgenyClock.reflected_scale_companion_agrees_with_branching_scale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:38:07.072481+00:00
-- url     : https://prove2.me/theorems/687d1b99-7d11-5763-ad62-b8d9bc0ae11f
-- title:
--   The Chapter 8 Z scale agrees with the branching scale companion
-- statement:
--   Use pointwise equality of the continuous W scales in their integrated formulas; the singleton endpoint does not change the integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (scaleZ)
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.reflected_scale_companion_agrees_with_branching_scale
    (q x : Time) (V : ℝ → ℝ) (W : Time → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → V t = W t.toNNReal) :
    Zscale (q : ℝ) V (x : ℝ) = scaleZ q W x := by sorry
