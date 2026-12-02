-- Prove2me | Theorems.hex_c0.hex_03.Thm_UnitaryProducts_PaperProof_commutatorSeries_withoutConstant
-- name    : UnitaryProducts.PaperProof.commutatorSeries_withoutConstant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:32.558073+00:00
-- url     : https://prove2.me/theorems/c0037f9c-4fb6-5dbb-9b7e-b5493080324a
-- title:
--   Paper Proof: commutator Series without Constant
-- statement:
--   Removing degree zero from the operator series subtracts the scalar identity term.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L356-L372
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L356-L372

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

theorem UnitaryProducts.PaperProof.commutatorSeries_withoutConstant [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) (Ω D : 𝕄) (ha : ‖adL Ω‖ < 2 * π) :
    commutatorSeries (withoutConstant c) Ω D = commutatorSeries c Ω D - (c 0 : ℂ) • D := by sorry
