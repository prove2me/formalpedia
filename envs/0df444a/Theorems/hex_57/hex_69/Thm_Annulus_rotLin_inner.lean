-- Prove2me | Theorems.hex_57.hex_69.Thm_Annulus_rotLin_inner
-- name    : Annulus.rotLin_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:16.003887+00:00
-- url     : https://prove2.me/theorems/5769334e-b5b8-508f-a1a0-fa455ec9177e
-- title:
--   Annulus: rot Lin inner
-- statement:
--   The Annulus construction uses the rot Lin inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L145-L152
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L145-L152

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

theorem Annulus.rotLin_inner {e : Plane} (he : ‖e‖ = 1) (x y : Plane) :
    inner ℝ (rotLin e x) (rotLin e y) = inner ℝ x y := by sorry
