-- Prove2me | Theorems.hex_d4.hex_45.Thm_UnitaryProducts_PaperProof_closedCell_endpoints
-- name    : UnitaryProducts.PaperProof.closedCell_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:31:46.945844+00:00
-- url     : https://prove2.me/theorems/d4454518-892e-51e4-b316-b7c9dc1fd3ce
-- title:
--   Paper Proof: closed Cell endpoints
-- statement:
--   Both closed-form matrix endpoints equal the end-value multiplier N.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean#L106-L124
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean#L106-L124

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.closedCell_endpoints {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (D : 𝕄) : closedCell Ω hΩ D (-1 / 2) = frameOp Ω D ∧
      closedCell Ω hΩ D (1 / 2) = frameOp Ω D := by sorry
