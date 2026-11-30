-- Prove2me | Theorems.hex_ac.hex_46.Thm_Annulus_Plank_crossPt_mem_left
-- name    : Annulus.Plank.crossPt_mem_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:05:58.356048+00:00
-- url     : https://prove2.me/theorems/ac467e96-3969-5055-ac3a-cc75906b896a
-- title:
--   Plank: cross Pt mem left
-- statement:
--   The Plank construction uses the cross Pt mem left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L187-L191
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L187-L191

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

theorem Annulus.Plank.crossPt_mem_left (P Q : Plank) : P.crossPt Q ∈ P.centerLine := by sorry
