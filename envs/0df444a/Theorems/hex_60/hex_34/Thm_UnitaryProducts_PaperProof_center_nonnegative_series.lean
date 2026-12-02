-- Prove2me | Theorems.hex_60.hex_34.Thm_UnitaryProducts_PaperProof_center_nonnegative_series
-- name    : UnitaryProducts.PaperProof.center_nonnegative_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:50.632864+00:00
-- url     : https://prove2.me/theorems/603458dc-a45f-5de1-bb98-0099ee8ce95e
-- title:
--   Paper Proof: center nonnegative series
-- statement:
--   The cosecant center coefficients satisfy the general series hypotheses.
--   Their signs come from pairing the decreasing terms of the alternating partial fractions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L108-L110
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L108-L110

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

theorem UnitaryProducts.PaperProof.center_nonnegative_series : NonnegativeSeries centerCoeff := by sorry
