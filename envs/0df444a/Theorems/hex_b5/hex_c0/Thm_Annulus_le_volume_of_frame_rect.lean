-- Prove2me | Theorems.hex_b5.hex_c0.Thm_Annulus_le_volume_of_frame_rect
-- name    : Annulus.le_volume_of_frame_rect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:39.490822+00:00
-- url     : https://prove2.me/theorems/b5c0a8b1-cb34-5784-ae6a-96f77672f017
-- title:
--   Annulus: le volume of frame rect
-- statement:
--   A set containing the frame image of a coordinate rectangle has at least its area.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L98-L105
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L98-L105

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

theorem Annulus.le_volume_of_frame_rect {c e : Plane} (he : ‖e‖ = 1) {S : Set Plane} {a b a' b' : ℝ}
    (hab : a ≤ b) (hS : ∀ p : ℝ × ℝ, p.1 ∈ Icc a b → p.2 ∈ Icc a' b' → frame c e p ∈ S) :
    ENNReal.ofReal ((b - a) * (b' - a')) ≤ volume S := by sorry
