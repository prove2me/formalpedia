-- Prove2me | Theorems.hex_b0.hex_e4.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm_derivative
-- name    : UnitaryProducts.PaperProof.NonnegativeSeries.summable_norm_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:56.983828+00:00
-- url     : https://prove2.me/theorems/b0e4625c-80ca-55ad-a23f-ccf1b09b3b90
-- title:
--   Nonnegative Series: summable norm derivative
-- statement:
--   Absolute convergence of the noncommutative derivative series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L239-L247
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L239-L247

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

theorem UnitaryProducts.PaperProof.NonnegativeSeries.summable_norm_derivative {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) {a b : A} {r : ℝ}
    (ha : ‖a‖ ≤ r) (hr : r < 2 * π) :
    Summable (fun n ↦ ‖(c n : ℂ) • cubicPowDerivative a b n‖) := by sorry
