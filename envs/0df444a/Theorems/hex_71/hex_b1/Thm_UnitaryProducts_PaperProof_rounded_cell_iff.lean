-- Prove2me | Theorems.hex_71.hex_b1.Thm_UnitaryProducts_PaperProof_rounded_cell_iff
-- name    : UnitaryProducts.PaperProof.rounded_cell_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:28.329054+00:00
-- url     : https://prove2.me/theorems/71b14fdf-d23d-5c21-84bb-8e29ca0b9b08
-- title:
--   Paper Proof: rounded cell iff
-- statement:
--   Section 4.1: the rounded cell includes its left tie and excludes its right tie.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellGeometry.lean#L30-L37
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellGeometry.lean#L30-L37

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
set_option autoImplicit true
@[expose] public section
public section
open Set Real
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.rounded_cell_iff (t : ℝ) (j : ℤ) :
    clock t = j ↔ -(1 / 2 : ℝ) ≤ t - j ∧ t - j < 1 / 2 := by sorry
