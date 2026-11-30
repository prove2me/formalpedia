-- Prove2me | Theorems.hex_97.hex_7e.Thm_Annulus_exists_chord_of_mem_hull
-- name    : Annulus.exists_chord_of_mem_hull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:05.141638+00:00
-- url     : https://prove2.me/theorems/977ee666-4968-465c-9672-093a7cb43f7c
-- title:
--   Annulus: exists chord of mem hull
-- statement:
--   Any line `{⟨x, m⟩ = k}` meeting the hull meets one of the two chords, provided the
--   chords share a point.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L43-L113
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L43-L113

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

theorem Annulus.exists_chord_of_mem_hull {P Q : Plank} {c : Plane} (hcP : c ∈ chord P)
    (hcQ : c ∈ chord Q) (m : Plane) {y : Plane} (hy : y ∈ hull P Q) :
    ∃ z ∈ chord P ∪ chord Q, inner ℝ z m = inner ℝ y m := by sorry
