-- Prove2me | Theorems.hex_5d.hex_b1.Thm_UnitaryProducts_PaperProof_integralCell_norm_eq_integral
-- name    : UnitaryProducts.PaperProof.integralCell_norm_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:30:19.765723+00:00
-- url     : https://prove2.me/theorems/5db1caaa-e37b-599d-98e4-bd8918fb2a91
-- title:
--   Paper Proof: integral Cell norm eq integral
-- statement:
--   The final equality in Lemma A.1: unitary invariance applied to the
--   integrating-factor formula leaves exactly its center-plus-integral bracket.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L356-L362
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L356-L362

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

theorem UnitaryProducts.PaperProof.integralCell_norm_eq_integral {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (D : 𝕄) (τ : ℝ) :
    ‖integralCell Ω D τ‖ = ‖integralCell Ω D 0 +
      ∫ s in (0 : ℝ)..τ, s • (evol Ω (-s) * D * evol Ω s)‖ := by sorry
