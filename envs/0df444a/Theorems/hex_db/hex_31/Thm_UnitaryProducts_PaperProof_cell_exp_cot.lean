-- Prove2me | Theorems.hex_db.hex_31.Thm_UnitaryProducts_PaperProof_cell_exp_cot
-- name    : UnitaryProducts.PaperProof.cell_exp_cot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:46.055347+00:00
-- url     : https://prove2.me/theorems/db31af2b-dfd3-535d-bc6d-ce9de035ea3d
-- title:
--   Paper Proof: cell exp cot
-- statement:
--   The paired-sign trigonometric identity in the endpoint calculation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L42-L59
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L42-L59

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

theorem UnitaryProducts.PaperProof.cell_exp_cot {x : ℝ} (hs : Real.sin (x / 2) ≠ 0) :
    Complex.exp (I * x / 2) * ((Real.cot (x / 2) : ℂ) - I) =
        1 / (Real.sin (x / 2) : ℂ) ∧
    Complex.exp (-(I * x / 2)) * ((Real.cot (x / 2) : ℂ) + I) =
        1 / (Real.sin (x / 2) : ℂ) := by sorry
