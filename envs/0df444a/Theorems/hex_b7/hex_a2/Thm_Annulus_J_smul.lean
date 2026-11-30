-- Prove2me | Theorems.hex_b7.hex_a2.Thm_Annulus_J_smul
-- name    : Annulus.J_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:10.067546+00:00
-- url     : https://prove2.me/theorems/b7a2f0cd-1538-5dd1-aa2d-0baad4cbfd76
-- title:
--   Annulus: J smul
-- statement:
--   The Annulus construction uses the J smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L60-L61
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L60-L61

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

theorem Annulus.J_smul (a : ℝ) (x : Plane) : J (a • x) = a • J x := by sorry
