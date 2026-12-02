-- Prove2me | Theorems.hex_c9.hex_aa.Thm_UnitaryProducts_PaperProof_integralCell_spec
-- name    : UnitaryProducts.PaperProof.integralCell_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:30:26.204794+00:00
-- url     : https://prove2.me/theorems/c9aab9c4-e274-5e09-abe0-ccefe3a76358
-- title:
--   Paper Proof: integral Cell spec
-- statement:
--   The continuously differentiable construction satisfies the paper's literal
--   center-series equation. The series is read as a sum of iterated commutators.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L381-L402
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L381-L402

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

theorem UnitaryProducts.PaperProof.integralCell_spec {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwid : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ContDiff ℝ 1 (integralCell Ω D) ∧
    ∀ τ : ℝ, evol Ω (-τ) * integralCell Ω D τ * evol Ω τ =
      -(∑' n : ℕ, (centerCoeff n : ℂ) • (adL Ω ^ n) D) +
      ∫ s in (0 : ℝ)..τ, s • (evol Ω (-s) * D * evol Ω s) := by sorry
