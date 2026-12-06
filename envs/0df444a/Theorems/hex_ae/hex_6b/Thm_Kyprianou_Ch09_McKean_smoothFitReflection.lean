-- Prove2me | Theorems.hex_ae.hex_6b.Thm_Kyprianou_Ch09_McKean_smoothFitReflection
-- name    : Kyprianou.Ch09.McKean.smoothFitReflection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T02:58:39.361397+00:00
-- url     : https://prove2.me/theorems/ae6b1027-733f-59f2-819f-0719a9b9ef73
-- title:
--   Reflect convexity and fit across the origin
-- statement:
--   Transport one-sided derivatives and their equality under log-coordinate reflection.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Order.Group.Pointwise.Interval

open Set Kyprianou.Ch09.B1
open scoped Pointwise
set_option autoImplicit false

/-- Smooth fit, including both one-sided derivatives, is preserved by
reflection about zero, which exchanges the left and right sides. -/

theorem Kyprianou.Ch09.McKean.smoothFitReflection (v : ℝ → ℝ) (x : ℝ) :
    SmoothFitAt (fun y => v (-y)) x ↔ SmoothFitAt v (-x) := by sorry
