-- Prove2me | Theorems.hex_cb.hex_7e.Thm_Annulus_chord_subset_hull_right
-- name    : Annulus.chord_subset_hull_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:43.822152+00:00
-- url     : https://prove2.me/theorems/cb7ed765-b9cb-4f5f-a9d8-630bc5e21dea
-- title:
--   Annulus: chord subset hull right
-- statement:
--   The Annulus construction uses the chord subset hull right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L38-L39
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L38-L39

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.chord_subset_hull_right (P Q : Plank) : chord Q ⊆ hull P Q := by sorry
