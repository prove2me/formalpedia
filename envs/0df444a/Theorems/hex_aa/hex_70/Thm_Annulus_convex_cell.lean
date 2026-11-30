-- Prove2me | Theorems.hex_aa.hex_70.Thm_Annulus_convex_cell
-- name    : Annulus.convex_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:49.933132+00:00
-- url     : https://prove2.me/theorems/aa700e15-d6c2-5677-9c23-8fdc605ebb8f
-- title:
--   Annulus: convex cell
-- statement:
--   The Annulus construction uses the convex cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L98-L118
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L98-L118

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

theorem Annulus.convex_cell (P : ι → Plank) (S A : Finset ι) : Convex ℝ (cell P S A) := by sorry
