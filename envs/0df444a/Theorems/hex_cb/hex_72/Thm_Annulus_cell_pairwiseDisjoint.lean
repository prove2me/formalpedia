-- Prove2me | Theorems.hex_cb.hex_72.Thm_Annulus_cell_pairwiseDisjoint
-- name    : Annulus.cell_pairwiseDisjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:03.282556+00:00
-- url     : https://prove2.me/theorems/cb72e8ff-8dae-56c7-b949-e13f52450e86
-- title:
--   Annulus: cell pairwise Disjoint
-- statement:
--   The Annulus construction uses the cell pairwise Disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L165-L183
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L165-L183

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Annulus.cell_pairwiseDisjoint (P : ι → Plank) (S : Finset ι) :
    (↑S.powerset : Set (Finset ι)).PairwiseDisjoint (cell P S) := by sorry
