-- Prove2me | Theorems.hex_93.hex_8d.Thm_Annulus_radius_le_one_of_ball_subset
-- name    : Annulus.radius_le_one_of_ball_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:15.076138+00:00
-- url     : https://prove2.me/theorems/938d325c-61c8-4438-9846-4844462bcdf3
-- title:
--   Annulus: radius le one of ball subset
-- statement:
--   A ball contained in the unit disk has radius at most `1`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Vitali.lean#L31-L48
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Vitali.lean#L31-L48

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.radius_le_one_of_ball_subset {c : Plane} {s : ℝ} (h : ball c s ⊆ unitDisk) : s ≤ 1 := by sorry
