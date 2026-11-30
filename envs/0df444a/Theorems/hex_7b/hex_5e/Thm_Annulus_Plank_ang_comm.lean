-- Prove2me | Theorems.hex_7b.hex_5e.Thm_Annulus_Plank_ang_comm
-- name    : Annulus.Plank.ang_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:21.442143+00:00
-- url     : https://prove2.me/theorems/7b5e12c9-196b-5e99-9220-3ca9511d7cd4
-- title:
--   Plank: ang comm
-- statement:
--   The Plank construction uses the ang comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L250-L251
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L250-L251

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

theorem Annulus.Plank.ang_comm (P Q : Plank) : P.ang Q = Q.ang P := by sorry
