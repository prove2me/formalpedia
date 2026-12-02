-- Prove2me | Theorems.hex_c9.hex_e1.Thm_UnitaryProducts_PaperProof_cell_scalar_endpoint
-- name    : UnitaryProducts.PaperProof.cell_scalar_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:54.837555+00:00
-- url     : https://prove2.me/theorems/c9e1e794-2a01-5eb0-978d-f9677bae1987
-- title:
--   Paper Proof: cell scalar endpoint
-- statement:
--   Both scalar endpoint integrals, including the zero mode, give the prescribed
--   multiplier after subtracting the center series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L77-L101
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L77-L101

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

theorem UnitaryProducts.PaperProof.cell_scalar_endpoint {x : ℝ} (hx : |x| < 2 * π) {τ : ℝ}
    (hτ : τ = 1 / 2 ∨ τ = -1 / 2) :
    (∫ s in (0 : ℝ)..τ, (s : ℂ) * Complex.exp (I * s * x)) =
      ((frameMult x - frameMult (x / 2) / 2 : ℝ) : ℂ) +
        Complex.exp (I * τ * x) * (frameMult x : ℂ) := by sorry
