-- Prove2me | Theorems.hex_c1.hex_8e.Thm_SoberonConvexBody_measurableSet_linearRadialSet
-- name    : SoberonConvexBody.measurableSet_linearRadialSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:22.698452+00:00
-- url     : https://prove2.me/theorems/c18e461c-5f12-5f0a-9918-5494f91d7648
-- title:
--   Soberon Convex Body: measurable Set linear Radial Set
-- statement:
--   The linear first-order radial model is measurable.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L45-L53
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L45-L53

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.measurableSet_linearRadialSet (tau eps : ℝ) :
    MeasurableSet (linearRadialSet tau eps) := by sorry
