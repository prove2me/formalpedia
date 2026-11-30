-- Prove2me | Theorems.hex_d3.hex_33.Thm_Annulus_two_div_pi_mul_le_sin
-- name    : Annulus.two_div_pi_mul_le_sin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:29.738068+00:00
-- url     : https://prove2.me/theorems/d3330d65-424b-5a44-8772-b303cdbaf561
-- title:
--   Annulus: two div pi mul le sin
-- statement:
--   Jordan's inequality `2x/π ≤ sin x` on `[0, π/2]`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L88-L91
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L88-L91

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.two_div_pi_mul_le_sin {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    2 / π * x ≤ Real.sin x := by sorry
