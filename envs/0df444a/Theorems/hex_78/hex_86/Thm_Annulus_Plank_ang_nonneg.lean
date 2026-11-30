-- Prove2me | Theorems.hex_78.hex_86.Thm_Annulus_Plank_ang_nonneg
-- name    : Annulus.Plank.ang_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:15.413636+00:00
-- url     : https://prove2.me/theorems/78865fee-9b83-5cd0-b7be-5159b3cbe9bd
-- title:
--   Plank: ang nonneg
-- statement:
--   The Plank construction uses the ang nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L253-L253
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L253-L253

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

theorem Annulus.Plank.ang_nonneg (P Q : Plank) : 0 ≤ P.ang Q := by sorry
