-- Prove2me | Theorems.hex_5b.hex_5e.Thm_UnitaryProducts_PaperProof_scalarSeries_withoutConstant
-- name    : UnitaryProducts.PaperProof.scalarSeries_withoutConstant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:30.678172+00:00
-- url     : https://prove2.me/theorems/5b5ea495-699c-5829-beb4-593028e1bf19
-- title:
--   Paper Proof: scalar Series without Constant
-- statement:
--   The scalar value after removing degree zero is exactly `g(w)-g(0)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L342-L353
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L342-L353

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.scalarSeries_withoutConstant {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    scalarSeries (withoutConstant c) w = scalarSeries c w - c 0 := by sorry
