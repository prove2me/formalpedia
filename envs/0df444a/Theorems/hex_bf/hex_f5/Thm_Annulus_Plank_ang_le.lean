-- Prove2me | Theorems.hex_bf.hex_f5.Thm_Annulus_Plank_ang_le
-- name    : Annulus.Plank.ang_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:13.963883+00:00
-- url     : https://prove2.me/theorems/bff50824-bfa6-5dc7-a35a-2d928c1a27d7
-- title:
--   Plank: ang le
-- statement:
--   The Plank construction uses the ang le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L259-L260
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L259-L260

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank

theorem Annulus.Plank.ang_le (P Q : Plank) : P.ang Q ≤ π / 2 := by sorry
