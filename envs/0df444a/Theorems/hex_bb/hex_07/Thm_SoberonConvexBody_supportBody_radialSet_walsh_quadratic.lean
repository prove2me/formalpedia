-- Prove2me | Theorems.hex_bb.hex_07.Thm_SoberonConvexBody_supportBody_radialSet_walsh_quadratic
-- name    : SoberonConvexBody.supportBody_radialSet_walsh_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:35.69147+00:00
-- url     : https://prove2.me/theorems/bb078fa3-a898-5ccb-b7bd-6b9ed0693cc1
-- title:
--   Soberon Convex Body: support Body radial Set walsh quadratic
-- statement:
--   Uniform version of the Wulff/exact-radial comparison.  All quantitative
--   constants are chosen once for a fixed tensor parameter `tau`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L374-L482
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L374-L482

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.supportBody_radialSet_walsh_quadratic (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps, |eps| < eps0 → ∀ c I,
        |walsh (supportMeasure tau eps) c I -
          walsh (radialMeasure tau eps) c I| ≤ C * eps^2 := by sorry
