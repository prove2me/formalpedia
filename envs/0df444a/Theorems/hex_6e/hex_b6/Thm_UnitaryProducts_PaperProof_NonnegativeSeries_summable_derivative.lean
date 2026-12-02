-- Prove2me | Theorems.hex_6e.hex_b6.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_derivative
-- name    : UnitaryProducts.PaperProof.NonnegativeSeries.summable_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:20:45.618581+00:00
-- url     : https://prove2.me/theorems/6eb67ed5-857f-5cc4-b428-dbd85680c4b9
-- title:
--   Nonnegative Series: summable derivative
-- statement:
--   The derivative coefficient series converges throughout the original open disc.
--   This is the standard differentiation theorem for locally uniformly convergent
--   holomorphic series, applied to scalar monomials.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L133-L158
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L133-L158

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

theorem UnitaryProducts.PaperProof.NonnegativeSeries.summable_derivative {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * π) :
    Summable (fun n ↦ c n * n * r ^ (n - 1)) := by sorry
