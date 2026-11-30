-- Prove2me | Theorems.hex_a6.hex_a5.Thm_SoberonConvexBody_direction_pos_smul
-- name    : SoberonConvexBody.direction_pos_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:22.714015+00:00
-- url     : https://prove2.me/theorems/a6a58fb2-ffc4-5bcf-9baa-6f4a8922d4c5
-- title:
--   Soberon Convex Body: direction pos smul
-- statement:
--   Positive scalar multiplication does not change the radial direction.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L67-L70
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L67-L70

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.direction_pos_smul {r : ℝ} (hr : 0 < r) {x : E4} (_hx : x ≠ 0) :
    direction (r • x) = direction x := by sorry
