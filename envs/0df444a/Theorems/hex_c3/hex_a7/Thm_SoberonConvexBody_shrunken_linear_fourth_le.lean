-- Prove2me | Theorems.hex_c3.hex_a7.Thm_SoberonConvexBody_shrunken_linear_fourth_le
-- name    : SoberonConvexBody.shrunken_linear_fourth_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:27.21158+00:00
-- url     : https://prove2.me/theorems/c3a78744-9386-4b14-b624-e09f6936b941
-- title:
--   Soberon Convex Body: shrunken linear fourth le
-- statement:
--   If the linear radius is additionally decreased by `d`, with `d` at least
--   the quadratic Taylor error, then its fourth power lies below the exact radial
--   right-hand side.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L52-L93
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L52-L93

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.shrunken_linear_fourth_le
    {a d : ℝ} (ha : |a| ≤ 1) (hd0 : 0 ≤ d)
    (ha2d : a^2 ≤ d) (hdsmall : d ≤ 1 / 4) :
    (1 + a / 4 - d)^4 ≤ 1 + a := by sorry
