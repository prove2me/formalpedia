-- Prove2me | Theorems.hex_b4.hex_9f.Thm_UnitaryProducts_PaperProof_closedCell_eq_integralCell
-- name    : UnitaryProducts.PaperProof.closedCell_eq_integralCell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:15.071044+00:00
-- url     : https://prove2.me/theorems/b49f16d3-de05-585b-b772-d9dea2153257
-- title:
--   Paper Proof: closed Cell eq integral Cell
-- statement:
--   Differentiating the scalar formula and integrating its conjugated equation
--   identifies the closed-form matrix with its center-integral representation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean#L54-L82
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean#L54-L82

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

theorem UnitaryProducts.PaperProof.closedCell_eq_integralCell {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (D : 𝕄) (τ : ℝ) : closedCell Ω hΩ D τ = integralCell Ω D τ := by sorry
