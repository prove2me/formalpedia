-- Prove2me | Theorems.hex_86.hex_7f.Thm_SoberonConvexBody_linear_fourth_gap
-- name    : SoberonConvexBody.linear_fourth_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:08.065206+00:00
-- url     : https://prove2.me/theorems/867f2f77-81f5-5dde-8292-9dfc310e6329
-- title:
--   Soberon Convex Body: linear fourth gap
-- statement:
--   The fourth power of the first-order radius exceeds the exact radial
--   right-hand side by a nonnegative quadratic error.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L25-L47
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L25-L47

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.linear_fourth_gap {a : ℝ} (ha : |a| ≤ 1) :
    0 ≤ (1 + a / 4)^4 - (1 + a) ∧
      (1 + a / 4)^4 - (1 + a) ≤ a^2 / 2 := by sorry
