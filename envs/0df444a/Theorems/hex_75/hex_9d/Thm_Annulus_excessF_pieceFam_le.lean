-- Prove2me | Theorems.hex_75.hex_9d.Thm_Annulus_excessF_pieceFam_le
-- name    : Annulus.excessF_pieceFam_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:09.353529+00:00
-- url     : https://prove2.me/theorems/759dde16-7aa9-5ae4-b84e-4e238587d8a8
-- title:
--   Annulus: excess F piece Fam le
-- statement:
--   The Annulus construction uses the excess F piece Fam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L246-L281
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L246-L281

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
variable {ι : Type*} [Fintype ι]

theorem Annulus.excessF_pieceFam_le (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    excessF (pieceFam P hw) ≤ excessF P + ENNReal.ofReal (Fintype.card ι * (2 * w)) := by sorry
