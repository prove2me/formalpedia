-- Prove2me | Theorems.hex_4c.hex_0c.Thm_Annulus_J_sub
-- name    : Annulus.J_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:42.496871+00:00
-- url     : https://prove2.me/theorems/4c0c9034-8f8c-5b05-ac64-7795051054b8
-- title:
--   Annulus: J sub
-- statement:
--   The Annulus construction uses the J sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L66-L67
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L66-L67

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

theorem Annulus.J_sub (x y : Plane) : J (x - y) = J x - J y := by sorry
