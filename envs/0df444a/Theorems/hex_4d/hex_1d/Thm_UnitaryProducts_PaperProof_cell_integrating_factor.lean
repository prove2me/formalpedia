-- Prove2me | Theorems.hex_4d.hex_1d.Thm_UnitaryProducts_PaperProof_cell_integrating_factor
-- name    : UnitaryProducts.PaperProof.cell_integrating_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:30:11.044136+00:00
-- url     : https://prove2.me/theorems/4d1df876-a936-5098-b3ec-a69bcfcb2908
-- title:
--   Paper Proof: cell integrating factor
-- statement:
--   Lemma A.1: integration of the conjugated derivative from zero to local time
--   produces the displayed variation-of-constants formula, with the actual value `Y 0`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L235-L253
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L235-L253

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

theorem UnitaryProducts.PaperProof.cell_integrating_factor (Ω D : 𝕄) {Y : ℝ → 𝕄}
    (hY : ∀ t, HasDerivAt Y (t • D - I • (Ω * Y t - Y t * Ω)) t) (τ : ℝ) :
    Y τ = evol Ω τ * (Y 0 + ∫ σ in (0 : ℝ)..τ,
      σ • (evol Ω (-σ) * D * evol Ω σ)) * evol Ω (-τ) := by sorry
