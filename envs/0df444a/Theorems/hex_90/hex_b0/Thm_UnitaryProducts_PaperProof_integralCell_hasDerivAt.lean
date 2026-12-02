-- Prove2me | Theorems.hex_90.hex_b0.Thm_UnitaryProducts_PaperProof_integralCell_hasDerivAt
-- name    : UnitaryProducts.PaperProof.integralCell_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:20:23.62336+00:00
-- url     : https://prove2.me/theorems/90b0d1a2-e58d-5984-8426-ea7bec8fd25d
-- title:
--   Paper Proof: integral Cell has Deriv At
-- statement:
--   Differentiating the canonical construction specializes the arbitrary-center formula.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L203-L208
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L203-L208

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

theorem UnitaryProducts.PaperProof.integralCell_hasDerivAt (Ω D : 𝕄) (t : ℝ) :
    HasDerivAt (integralCell Ω D)
      (t • D - I • (Ω * integralCell Ω D t - integralCell Ω D t * Ω)) t := by sorry
