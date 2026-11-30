-- Prove2me | Theorems.hex_9e.hex_a8.Thm_Annulus_Plank_sin_ang_pos
-- name    : Annulus.Plank.sin_ang_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:37.856545+00:00
-- url     : https://prove2.me/theorems/9ea80db4-32eb-5cfc-85c9-dc54fc381705
-- title:
--   Plank: sin ang pos
-- statement:
--   The Plank construction uses the sin ang pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L153-L154
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L153-L154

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

theorem Annulus.Plank.sin_ang_pos {P Q : Plank} (h : P.ang Q ≠ 0) : 0 < |inner ℝ (J P.n) Q.n| := by sorry
