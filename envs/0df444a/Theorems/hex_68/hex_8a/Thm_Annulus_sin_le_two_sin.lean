-- Prove2me | Theorems.hex_68.hex_8a.Thm_Annulus_sin_le_two_sin
-- name    : Annulus.sin_le_two_sin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:56.20478+00:00
-- url     : https://prove2.me/theorems/688a73b5-a956-5c19-8ac6-4a468e9a48da
-- title:
--   Annulus: sin le two sin
-- statement:
--   If `0 ≤ x < 2β` with `x, β ≤ π/2`, then `sin x ≤ 2 sin β`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L75-L85
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L75-L85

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

theorem Annulus.sin_le_two_sin {x β : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) (hβ' : β ≤ π / 2)
    (hxβ : x ≤ 2 * β) : Real.sin x ≤ 2 * Real.sin β := by sorry
