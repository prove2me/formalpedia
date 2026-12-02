-- Prove2me | Theorems.hex_5d.hex_b2.Thm_UnitaryProducts_PaperProof_cell_scalar_integral
-- name    : UnitaryProducts.PaperProof.cell_scalar_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:43.019998+00:00
-- url     : https://prove2.me/theorems/5db23eb2-91fe-5269-b3ec-765462db7819
-- title:
--   Paper Proof: cell scalar integral
-- statement:
--   The scalar integral in the endpoint calculation, evaluated by its antiderivative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L22-L39
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L22-L39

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

theorem UnitaryProducts.PaperProof.cell_scalar_integral {x : ℝ} (hx : x ≠ 0) (τ : ℝ) :
    (∫ s in (0 : ℝ)..τ, (s : ℂ) * Complex.exp (I * s * x)) =
      (Complex.exp (I * τ * x) * (1 - I * τ * x) - 1) / (x : ℂ)^2 := by sorry
