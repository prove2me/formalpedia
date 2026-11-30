-- Prove2me | Theorems.hex_7c.hex_72.Thm_Annulus_Plank_sin_ang_eq
-- name    : Annulus.Plank.sin_ang_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:24.397741+00:00
-- url     : https://prove2.me/theorems/7c724f21-1a65-5230-b1c9-8f8e3468c147
-- title:
--   Plank: sin ang eq
-- statement:
--   The Plank construction uses the sin ang eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L130-L130
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L130-L130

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

theorem Annulus.Plank.sin_ang_eq (P Q : Plank) : Real.sin (P.ang Q) = |inner ℝ (J P.n) Q.n| := by sorry
