-- Prove2me | Theorems.hex_73.hex_3c.Thm_UnitaryProducts_PaperProof_rounded_endpoint_cells
-- name    : UnitaryProducts.PaperProof.rounded_endpoint_cells
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:02:51.527143+00:00
-- url     : https://prove2.me/theorems/733cb4fb-e2e4-5fb1-ad34-f3e9c4491a22
-- title:
--   Paper Proof: rounded endpoint cells
-- statement:
--   Section 4.1: the first and last rounded cells are exactly half-cells;
--   the final endpoint belongs to the last cell.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellGeometry.lean#L55-L76
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellGeometry.lean#L55-L76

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

theorem UnitaryProducts.PaperProof.rounded_endpoint_cells {T : ℕ} (hT : 1 ≤ T) :
    clock ⁻¹' {(0 : ℤ)} ∩ Icc (0 : ℝ) T = Ico 0 (1 / 2) ∧
    clock ⁻¹' {(T : ℤ)} ∩ Icc (0 : ℝ) T = Icc ((T : ℝ) - 1 / 2) T := by sorry
