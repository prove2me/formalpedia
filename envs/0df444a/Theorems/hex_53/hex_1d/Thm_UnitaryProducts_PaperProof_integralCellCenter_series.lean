-- Prove2me | Theorems.hex_53.hex_1d.Thm_UnitaryProducts_PaperProof_integralCellCenter_series
-- name    : UnitaryProducts.PaperProof.integralCellCenter_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:58.311183+00:00
-- url     : https://prove2.me/theorems/531de515-ce39-56cb-afa1-440d008d57ec
-- title:
--   Paper Proof: integral Cell Center series
-- statement:
--   The matrix center is the negative of the cosecant's nonnegative power series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L117-L126
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L117-L126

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

theorem UnitaryProducts.PaperProof.integralCellCenter_series [NeZero d] {Ω : 𝕄} (D : 𝕄)
    (ha : ‖adL Ω‖ < 2 * π) :
    Summable (fun n : ℕ ↦ (centerCoeff n : ℂ) • (adL Ω ^ n) D) ∧
    integralCellCenter Ω D = -∑' n : ℕ, (centerCoeff n : ℂ) • (adL Ω ^ n) D := by sorry
