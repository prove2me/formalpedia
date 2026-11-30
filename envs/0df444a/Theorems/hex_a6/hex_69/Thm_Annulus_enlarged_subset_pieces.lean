-- Prove2me | Theorems.hex_a6.hex_69.Thm_Annulus_enlarged_subset_pieces
-- name    : Annulus.enlarged_subset_pieces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:32.110586+00:00
-- url     : https://prove2.me/theorems/a669118c-b059-5353-9f64-3b7a238d1a6f
-- title:
--   Annulus: enlarged subset pieces
-- statement:
--   The Annulus construction uses the enlarged subset pieces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L90-L117
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L90-L117

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.enlarged_subset_pieces (Q : Plank) {w : ℝ} (hw : 0 < w) {x : Plane}
    (hx : x ∈ enlarged Q w) : ∃ j < nPieces Q w, x ∈ (piece Q hw j).carrier := by sorry
