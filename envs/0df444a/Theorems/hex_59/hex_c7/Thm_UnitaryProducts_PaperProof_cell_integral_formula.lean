-- Prove2me | Theorems.hex_59.hex_c7.Thm_UnitaryProducts_PaperProof_cell_integral_formula
-- name    : UnitaryProducts.PaperProof.cell_integral_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:58:51.210009+00:00
-- url     : https://prove2.me/theorems/59c781e1-0332-5e6a-ab77-d6561f4ef810
-- title:
--   Paper Proof: cell integral formula
-- statement:
--   The conjugated integral representation with the actual value at zero.
--   Its derivative satisfies the cell equation; the integrating-factor theorem below
--   derives this representation for every solution of that equation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L185-L200
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L185-L200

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

theorem UnitaryProducts.PaperProof.cell_integral_formula (Ω D : 𝕄) :
    let Z : ℝ → 𝕄 := fun τ ↦ evol Ω τ * (integralCell Ω D 0 +
      ∫ s in (0 : ℝ)..τ, s • (evol Ω (-s) * D * evol Ω s)) * evol Ω (-τ)
    (∀ τ, integralCell Ω D τ = Z τ) ∧ Z 0 = integralCell Ω D 0 ∧
      ∀ τ, HasDerivAt Z (τ • D - I • (Ω * Z τ - Z τ * Ω)) τ := by sorry
