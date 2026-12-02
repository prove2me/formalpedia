-- Prove2me | Theorems.hex_91.hex_f6.Thm_UnitaryProducts_PaperProof_integralCell_endpoints
-- name    : UnitaryProducts.PaperProof.integralCell_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:58:54.471477+00:00
-- url     : https://prove2.me/theorems/91f6f24e-ab76-5fda-bb80-64e9a0553464
-- title:
--   Paper Proof: integral Cell endpoints
-- statement:
--   The scalar endpoint identity gives both matrix endpoint values of the
--   center-integral construction; no periodicity hypothesis is used.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L304-L333
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L304-L333

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.integralCell_endpoints {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwid : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄)
    {τ : ℝ} (hτ : τ = 1 / 2 ∨ τ = -1 / 2) :
    integralCell Ω D τ = frameOp Ω D := by sorry
