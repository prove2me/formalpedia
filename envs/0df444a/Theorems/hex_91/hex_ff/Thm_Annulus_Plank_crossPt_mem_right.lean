-- Prove2me | Theorems.hex_91.hex_ff.Thm_Annulus_Plank_crossPt_mem_right
-- name    : Annulus.Plank.crossPt_mem_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:06.902148+00:00
-- url     : https://prove2.me/theorems/91ffa369-6d3d-5a1d-8935-65d735109393
-- title:
--   Plank: cross Pt mem right
-- statement:
--   The Plank construction uses the cross Pt mem right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L193-L197
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L193-L197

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

theorem Annulus.Plank.crossPt_mem_right {P Q : Plank} (h : P.ang Q ≠ 0) : P.crossPt Q ∈ Q.centerLine := by sorry
