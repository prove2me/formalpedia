-- Prove2me | Theorems.hex_49.hex_bd.Thm_Annulus_Plank_abs_inner_n_le
-- name    : Annulus.Plank.abs_inner_n_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:08.176136+00:00
-- url     : https://prove2.me/theorems/49bd17cb-844e-57bd-9923-395e59afbc9e
-- title:
--   Plank: abs inner n le
-- statement:
--   The Plank construction uses the abs inner n le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L255-L257
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L255-L257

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

theorem Annulus.Plank.abs_inner_n_le (P Q : Plank) : |inner ℝ P.n Q.n| ≤ 1 := by sorry
