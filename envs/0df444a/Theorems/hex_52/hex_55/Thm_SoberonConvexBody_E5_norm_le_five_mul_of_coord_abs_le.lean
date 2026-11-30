-- Prove2me | Theorems.hex_52.hex_55.Thm_SoberonConvexBody_E5_norm_le_five_mul_of_coord_abs_le
-- name    : SoberonConvexBody.E5_norm_le_five_mul_of_coord_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:11.849616+00:00
-- url     : https://prove2.me/theorems/52558f0e-ce65-5ee7-a3aa-fd212985943b
-- title:
--   Soberon Convex Body: E5 norm le five mul of coord abs le
-- statement:
--   A crude but convenient Euclidean norm bound in five coordinates.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L239-L258
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L239-L258

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.E5_norm_le_five_mul_of_coord_abs_le
    {v : E5} {a : ℝ} (ha : 0 ≤ a) (hcoord : ∀ i, |v i| ≤ a) :
    ‖v‖ ≤ 5 * a := by sorry
