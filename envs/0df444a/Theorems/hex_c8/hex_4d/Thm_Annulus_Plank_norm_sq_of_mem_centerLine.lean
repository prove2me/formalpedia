-- Prove2me | Theorems.hex_c8.hex_4d.Thm_Annulus_Plank_norm_sq_of_mem_centerLine
-- name    : Annulus.Plank.norm_sq_of_mem_centerLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:10.927634+00:00
-- url     : https://prove2.me/theorems/c84df356-ca1b-562d-b77f-5b8101fea4e1
-- title:
--   Plank: norm sq of mem center Line
-- statement:
--   The Plank construction uses the norm sq of mem center Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L170-L172
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L170-L172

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
open Annulus.Plank

theorem Annulus.Plank.norm_sq_of_mem_centerLine {P : Plank} {x : Plane} (hx : x ∈ P.centerLine) :
    ‖x‖ ^ 2 = P.mid ^ 2 + inner ℝ x (J P.n) ^ 2 := by sorry
