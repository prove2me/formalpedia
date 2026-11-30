-- Prove2me | Theorems.hex_4f.hex_c3.Thm_DirichletTransform_norm_carlsonLaplaceKernel
-- name    : DirichletTransform.norm_carlsonLaplaceKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:16.130987+00:00
-- url     : https://prove2.me/theorems/4fc3bdd8-413b-51cc-83a2-65795712c62a
-- title:
--   Dirichlet Transform: norm carlson Laplace Kernel
-- statement:
--   Pointwise norm of the complex-rate Gamma kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L79-L87
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L79-L87

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected
public import Definitions.hex_83.hex_9b.Def_Carlson_R_Laplace
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.norm_carlsonLaplaceKernel {a w : ℂ} {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w)‖ =
      Real.exp (-w.re * y) * y ^ (a.re - 1) := by sorry
