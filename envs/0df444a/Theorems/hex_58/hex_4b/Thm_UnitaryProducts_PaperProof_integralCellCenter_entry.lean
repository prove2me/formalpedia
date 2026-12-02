-- Prove2me | Theorems.hex_58.hex_4b.Thm_UnitaryProducts_PaperProof_integralCellCenter_entry
-- name    : UnitaryProducts.PaperProof.integralCellCenter_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:08.937995+00:00
-- url     : https://prove2.me/theorems/584bdc60-6844-52b4-95c9-3d624b3e5f95
-- title:
--   Paper Proof: integral Cell Center entry
-- statement:
--   The center in an eigenbasis is the negative scalar center multiplier.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L256-L282
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L256-L282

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

theorem UnitaryProducts.PaperProof.integralCellCenter_entry [NeZero d] {w : ℝ} (hw : w < 2 * π)
    {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (hwid : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) (p q : Fin d) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    (star U * integralCellCenter Ω D * U) p q =
      -((frameMult (hΩ.eigenvalues p - hΩ.eigenvalues q) -
        frameMult ((hΩ.eigenvalues p - hΩ.eigenvalues q) / 2) / 2 : ℝ) : ℂ) *
        (star U * D * U) p q := by sorry
