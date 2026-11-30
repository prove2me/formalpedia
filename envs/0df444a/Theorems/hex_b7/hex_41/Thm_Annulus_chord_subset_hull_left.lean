-- Prove2me | Theorems.hex_b7.hex_41.Thm_Annulus_chord_subset_hull_left
-- name    : Annulus.chord_subset_hull_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:09.885465+00:00
-- url     : https://prove2.me/theorems/b741d95e-0b8d-5765-a56f-851baf28540e
-- title:
--   Annulus: chord subset hull left
-- statement:
--   The Annulus construction uses the chord subset hull left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L35-L36
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L35-L36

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

theorem Annulus.chord_subset_hull_left (P Q : Plank) : chord P ⊆ hull P Q := by sorry
