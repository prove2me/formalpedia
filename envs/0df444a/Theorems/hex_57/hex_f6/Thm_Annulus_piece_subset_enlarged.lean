-- Prove2me | Theorems.hex_57.hex_f6.Thm_Annulus_piece_subset_enlarged
-- name    : Annulus.piece_subset_enlarged
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:44.899551+00:00
-- url     : https://prove2.me/theorems/57f65de6-0b64-4ccd-b0f1-b50ca08eb0cf
-- title:
--   Annulus: piece subset enlarged
-- statement:
--   The Annulus construction uses the piece subset enlarged property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L81-L88
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L81-L88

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

theorem Annulus.piece_subset_enlarged (Q : Plank) {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j < nPieces Q w) :
    (piece Q hw j).carrier ⊆ enlarged Q w := by sorry
