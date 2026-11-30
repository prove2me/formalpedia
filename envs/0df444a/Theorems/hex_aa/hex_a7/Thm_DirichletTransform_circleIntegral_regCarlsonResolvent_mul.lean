-- Prove2me | Theorems.hex_aa.hex_a7.Thm_DirichletTransform_circleIntegral_regCarlsonResolvent_mul
-- name    : DirichletTransform.circleIntegral_regCarlsonResolvent_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:27:15.278108+00:00
-- url     : https://prove2.me/theorems/aaa74e88-1255-43f0-8061-0d95d901931b
-- title:
--   Dirichlet Transform: circle Integral reg Carlson Resolvent mul
-- statement:
--   Moving the integrated resolvent through a circle integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L221-L245
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L221-L245

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.circleIntegral_regCarlsonResolvent_mul
    (n : ℕ) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (z : ι → ℂ)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere c R)) (hz : Set.range z ⊆ ball c R) :
    (∮ s in C(c, R), regCarlsonResolvent n b z s * f s) =
      regDirichletIntegral b (fun u => ∮ s in C(c, R), carlsonCauchyKernel n z u s * f s) := by sorry
