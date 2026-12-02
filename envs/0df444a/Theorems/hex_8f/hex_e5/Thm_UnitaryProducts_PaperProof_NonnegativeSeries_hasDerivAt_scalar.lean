-- Prove2me | Theorems.hex_8f.hex_e5.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_hasDerivAt_scalar
-- name    : UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivAt_scalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:59.340643+00:00
-- url     : https://prove2.me/theorems/8fe5cabc-3087-57c1-ac71-db30c870de66
-- title:
--   Nonnegative Series: has Deriv At scalar
-- statement:
--   The scalar derivative of `g` is its differentiated coefficient series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L265-L283
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L265-L283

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

theorem UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivAt_scalar {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * π) :
    HasDerivAt (scalarSeries c) (∑' n, c n * n * r ^ (n - 1)) r := by sorry
