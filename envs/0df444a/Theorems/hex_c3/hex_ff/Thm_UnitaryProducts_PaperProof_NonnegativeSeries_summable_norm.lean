-- Prove2me | Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm
-- name    : UnitaryProducts.PaperProof.NonnegativeSeries.summable_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:19:53.910224+00:00
-- url     : https://prove2.me/theorems/c3ff59a4-3504-5c73-b881-86be38b8624b
-- title:
--   Nonnegative Series: summable norm
-- statement:
--   Absolute convergence of the algebra-valued series inside the prescribed radius.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L165-L172
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L165-L172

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
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [CompleteSpace A]

theorem UnitaryProducts.PaperProof.NonnegativeSeries.summable_norm {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {a : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hr : r < 2 * π) :
    Summable (fun n ↦ ‖(c n : ℂ) • a ^ n‖) := by sorry
