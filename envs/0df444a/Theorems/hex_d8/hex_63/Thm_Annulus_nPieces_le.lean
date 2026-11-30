-- Prove2me | Theorems.hex_d8.hex_63.Thm_Annulus_nPieces_le
-- name    : Annulus.nPieces_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:23.391049+00:00
-- url     : https://prove2.me/theorems/d863dc5b-bf4f-5009-acf4-2e181b2335eb
-- title:
--   Annulus: n Pieces le
-- statement:
--   The Annulus construction uses the n Pieces le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L67-L71
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L67-L71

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

theorem Annulus.nPieces_le (Q : Plank) {w : ℝ} (hw : 0 < w) : nPieces Q w * w ≤ Q.width + w := by sorry
