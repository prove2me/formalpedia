-- Prove2me | Theorems.hex_d0.hex_a9.Thm_SoberonConvexBody_one_sub_one_sub_pow_four_le
-- name    : SoberonConvexBody.one_sub_one_sub_pow_four_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:46.651133+00:00
-- url     : https://prove2.me/theorems/d0a93a83-4ea5-5de0-b4ca-92c13bd9057b
-- title:
--   Soberon Convex Body: one sub one sub pow four le
-- statement:
--   A simple polynomial estimate for the loss of four-dimensional volume under
--   `(1-delta)`-homothety.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L179-L186
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L179-L186

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.one_sub_one_sub_pow_four_le
    {delta : ℝ} (_h0 : 0 ≤ delta) (_h1 : delta ≤ 1) :
    1 - (1 - delta)^4 ≤ 4 * delta := by sorry
