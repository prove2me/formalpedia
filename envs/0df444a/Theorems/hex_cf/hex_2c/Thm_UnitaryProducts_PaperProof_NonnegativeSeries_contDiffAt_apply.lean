-- Prove2me | Theorems.hex_cf.hex_2c.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_contDiffAt_apply
-- name    : UnitaryProducts.PaperProof.NonnegativeSeries.contDiffAt_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:22.949002+00:00
-- url     : https://prove2.me/theorems/cf2c2924-72a3-58b1-abe5-911ddf691c63
-- title:
--   Nonnegative Series: cont Diff At apply
-- statement:
--   Smoothness of series evaluation composed with a linear map and an input.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L254-L261
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L254-L261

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

theorem UnitaryProducts.PaperProof.NonnegativeSeries.contDiffAt_apply {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (L : E →L[ℂ] (E →L[ℂ] E)) (a b : E) (ha : ‖L a‖ < 2 * π) :
    ContDiffAt ℂ 1 (fun p : E × E ↦ algebraSeries c (L p.1) p.2) (a, b) := by sorry
