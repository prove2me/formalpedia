-- Prove2me | Theorems.hex_91.hex_99.Thm_DirichletTransform_analyticOnNhd_regCarlsonResolvent
-- name    : DirichletTransform.analyticOnNhd_regCarlsonResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:20.36928+00:00
-- url     : https://prove2.me/theorems/9199a920-ae85-40c6-ae2a-2efcfae4d527
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson Resolvent
-- statement:
--   The regularized resolvent is analytic on the entire complement of the node convex
--   hull, not merely a half-plane. Integer powers require no choice of logarithmic branch.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L132-L138
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L132-L138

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

theorem DirichletTransform.analyticOnNhd_regCarlsonResolvent (n : ℕ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (z : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonResolvent n b z) ((convexHull ℝ (Set.range z))ᶜ) := by sorry
