-- Prove2me | Theorems.hex_d1.hex_0b.Thm_Annulus_Plank_inner_sq_add
-- name    : Annulus.Plank.inner_sq_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:40.297344+00:00
-- url     : https://prove2.me/theorems/d10be947-68c2-534a-82e5-dff5641a4067
-- title:
--   Plank: inner sq add
-- statement:
--   The Plank construction uses the inner sq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L132-L134
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L132-L134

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

theorem Annulus.Plank.inner_sq_add (P Q : Plank) : inner ℝ P.n Q.n ^ 2 + inner ℝ (J P.n) Q.n ^ 2 = 1 := by sorry
