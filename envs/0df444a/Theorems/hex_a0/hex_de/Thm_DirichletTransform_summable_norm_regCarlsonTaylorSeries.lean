-- Prove2me | Theorems.hex_a0.hex_de.Thm_DirichletTransform_summable_norm_regCarlsonTaylorSeries
-- name    : DirichletTransform.summable_norm_regCarlsonTaylorSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:31.836587+00:00
-- url     : https://prove2.me/theorems/a0de81de-f869-56f0-8806-eb0e9704f073
-- title:
--   Dirichlet Transform: summable norm reg Carlson Taylor Series
-- statement:
--   Absolute convergence of the continued Taylor expansion at every complex
--   parameter vector and throughout the full node disk.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L157-L166
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L157-L166

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.summable_norm_regCarlsonTaylorSeries {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R))
    {z : ι → ℂ} (hz : ‖fun i => z i - A‖ < R) (b : ι → ℂ) :
    Summable (fun n => ‖(iteratedDeriv n f A / n.factorial) *
      regCarlsonR n (fun i => z i - A) b‖) := by sorry
