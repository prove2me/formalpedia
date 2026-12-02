-- Prove2me | Theorems.hex_c7.hex_37.Thm_UnitaryProducts_PaperProof_cell_entry_integrating_factor
-- name    : UnitaryProducts.PaperProof.cell_entry_integrating_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:12.303392+00:00
-- url     : https://prove2.me/theorems/c7377265-cfaf-54f7-a698-9284adc58a4e
-- title:
--   Paper Proof: cell entry integrating factor
-- statement:
--   Integrating the scalar cell equation after conjugation. This is the
--   entrywise form of the defining integral, with arbitrary center data.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L286-L300
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L286-L300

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

theorem UnitaryProducts.PaperProof.cell_entry_integrating_factor (x : ℝ) (a : ℂ) (y : ℝ → ℂ)
    (hy : ∀ t : ℝ, HasDerivAt y ((t : ℂ) * a - I * x * y t) t) (τ : ℝ) :
    Complex.exp (I * τ * x) * y τ = y 0 +
      (∫ s in (0 : ℝ)..τ, (s : ℂ) * Complex.exp (I * s * x)) * a := by sorry
