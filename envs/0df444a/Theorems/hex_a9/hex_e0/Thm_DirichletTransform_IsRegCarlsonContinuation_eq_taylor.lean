-- Prove2me | Theorems.hex_a9.hex_e0.Thm_DirichletTransform_IsRegCarlsonContinuation_eq_taylor
-- name    : DirichletTransform.IsRegCarlsonContinuation.eq_taylor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:55:13.132053+00:00
-- url     : https://prove2.me/theorems/a9e0dee6-22b8-510a-bdcd-ff26dc88bfc3
-- title:
--   Is Reg Carlson Continuation: eq taylor
-- statement:
--   Every entire continuation agrees with the Taylor construction wherever the
--   nodes lie in a disk of holomorphy of the scalar function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L119-L124
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L119-L124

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

theorem DirichletTransform.IsRegCarlsonContinuation.eq_taylor {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R))
    {z : ι → ℂ} (hz : ‖fun i => z i - A‖ < R)
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation f z G) :
    G = regCarlsonTaylorSeries A (fun n => iteratedDeriv n f A / n.factorial) z := by sorry
