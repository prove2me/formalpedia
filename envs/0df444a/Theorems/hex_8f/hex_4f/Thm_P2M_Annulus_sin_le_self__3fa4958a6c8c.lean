-- Prove2me | Theorems.hex_8f.hex_4f.Thm_P2M_Annulus_sin_le_self__3fa4958a6c8c
-- name    : P2M_Annulus_sin_le_self__3fa4958a6c8c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:09.416279+00:00
-- url     : https://prove2.me/theorems/8f4fa3bd-a177-5ac8-a17b-5ac7534b0135
-- title:
--   P2 M Annulus sin le self  3fa4958a6c8c: P2 M Annulus sin le self  3fa4958a6c8c
-- statement:
--   The P2 M Annulus sin le self  3fa4958a6c8c construction uses the P2 M Annulus sin le self  3fa4958a6c8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L93-L93
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L93-L93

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

theorem P2M_Annulus_sin_le_self__3fa4958a6c8c {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by sorry

alias «Annulus».«sin_le_self'» := P2M_Annulus_sin_le_self__3fa4958a6c8c
