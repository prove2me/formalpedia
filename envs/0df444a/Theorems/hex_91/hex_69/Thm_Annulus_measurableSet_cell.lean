-- Prove2me | Theorems.hex_91.hex_69.Thm_Annulus_measurableSet_cell
-- name    : Annulus.measurableSet_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:52.715137+00:00
-- url     : https://prove2.me/theorems/916934ae-1cd1-57d1-a752-45ea58149c86
-- title:
--   Annulus: measurable Set cell
-- statement:
--   The Annulus construction uses the measurable Set cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L121-L134
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L121-L134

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

theorem Annulus.measurableSet_cell (P : ι → Plank) (S A : Finset ι) : MeasurableSet (cell P S A) := by sorry
