-- Prove2me | Theorems.hex_84.hex_62.Thm_SoberonConvexBody_supportBody_radial_sandwich
-- name    : SoberonConvexBody.supportBody_radial_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:47.544552+00:00
-- url     : https://prove2.me/theorems/8462275a-a5f0-5de4-bd35-3413b35696d8
-- title:
--   Soberon Convex Body: support Body radial sandwich
-- statement:
--   Uniform Wulff/radial set sandwich.  The outer inclusion is exact and the
--   inner inclusion loses only `D * eps^2` in radial distance.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L203-L247
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L203-L247

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.supportBody_radial_sandwich (tau : ℝ) :
    ∃ eps0 D : ℝ, 0 < eps0 ∧ 0 ≤ D ∧
      ∀ eps, |eps| < eps0 →
        shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps ∧
        supportBody tau eps ⊆ linearRadialSet tau eps := by sorry
