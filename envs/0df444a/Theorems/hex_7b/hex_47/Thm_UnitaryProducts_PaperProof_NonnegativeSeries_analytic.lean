-- Prove2me | Theorems.hex_7b.hex_47.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_analytic
-- name    : UnitaryProducts.PaperProof.NonnegativeSeries.analytic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:52.622153+00:00
-- url     : https://prove2.me/theorems/7b4747ac-e814-540d-bfc5-bf1defc5d718
-- title:
--   Nonnegative Series: analytic
-- statement:
--   The generic series is analytic, hence smooth, on the open convergence ball.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L175-L180
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L175-L180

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

theorem UnitaryProducts.PaperProof.NonnegativeSeries.analytic {c : ℕ → ℝ} (hc : NonnegativeSeries c) :
    AnalyticOnNhd ℂ (algebraSeries c : A → A) (Metric.ball 0 (2 * π)) := by sorry
