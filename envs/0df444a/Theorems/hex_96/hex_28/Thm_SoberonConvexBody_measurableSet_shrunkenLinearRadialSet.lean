-- Prove2me | Theorems.hex_96.hex_28.Thm_SoberonConvexBody_measurableSet_shrunkenLinearRadialSet
-- name    : SoberonConvexBody.measurableSet_shrunkenLinearRadialSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:47.721411+00:00
-- url     : https://prove2.me/theorems/9628562d-449f-4cc3-8d35-7d2de2fc13f4
-- title:
--   Soberon Convex Body: measurable Set shrunken Linear Radial Set
-- statement:
--   The shrunken radial model is measurable.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L56-L64
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L56-L64

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.measurableSet_shrunkenLinearRadialSet (tau eps D : ℝ) :
    MeasurableSet (shrunkenLinearRadialSet tau eps D) := by sorry
