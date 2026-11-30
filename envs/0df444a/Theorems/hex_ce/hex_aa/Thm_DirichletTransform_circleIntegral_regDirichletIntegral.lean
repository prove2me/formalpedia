-- Prove2me | Theorems.hex_ce.hex_aa.Thm_DirichletTransform_circleIntegral_regDirichletIntegral
-- name    : DirichletTransform.circleIntegral_regDirichletIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:26:41.788491+00:00
-- url     : https://prove2.me/theorems/ceaab4e0-1dab-5fca-a390-ce9eb5e9db7a
-- title:
--   Dirichlet Transform: circle Integral reg Dirichlet Integral
-- statement:
--   A continuous kernel on the circle times the simplex may be integrated in either
--   order against a native regularized Dirichlet density. Compactness bounds the kernel;
--   the density itself need not be continuous at the boundary.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L184-L218
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L184-L218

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

theorem DirichletTransform.circleIntegral_regDirichletIntegral
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    {F : ℂ → (ι → ℝ) → ℂ}
    (hF : ContinuousOn (fun p : ℂ × (ι → ℝ) => F p.1 p.2)
      (sphere c R ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι)) :
    (∮ s in C(c, R), regDirichletIntegral b (F s)) =
      regDirichletIntegral b (fun u => ∮ s in C(c, R), F s u) := by sorry
