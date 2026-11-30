-- Prove2me | Theorems.hex_a1.hex_4a.Thm_Annulus_holeF_pieceFam_subset
-- name    : Annulus.holeF_pieceFam_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:46.129138+00:00
-- url     : https://prove2.me/theorems/a14a646e-1dd3-59b2-af39-aa39910b4365
-- title:
--   Annulus: hole F piece Fam subset
-- statement:
--   The Annulus construction uses the hole F piece Fam subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L175-L182
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L175-L182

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
omit [Fintype ι]

theorem Annulus.holeF_pieceFam_subset (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    holeF (pieceFam P hw) ⊆ holeF P := by sorry
