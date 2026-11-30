-- Prove2me | Theorems.hex_52.hex_38.Thm_Annulus_cell_subset_holeS
-- name    : Annulus.cell_subset_holeS
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:53.593786+00:00
-- url     : https://prove2.me/theorems/52383778-15da-598e-b2c0-16194fb340b1
-- title:
--   Annulus: cell subset hole S
-- statement:
--   The Annulus construction uses the cell subset hole S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L137-L146
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L137-L146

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

theorem Annulus.cell_subset_holeS (P : ι → Plank) (S A : Finset ι) : cell P S A ⊆ holeS P S := by sorry
