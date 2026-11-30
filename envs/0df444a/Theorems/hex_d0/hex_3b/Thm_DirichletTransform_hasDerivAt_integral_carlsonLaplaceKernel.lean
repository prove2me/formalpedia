-- Prove2me | Theorems.hex_d0.hex_3b.Thm_DirichletTransform_hasDerivAt_integral_carlsonLaplaceKernel
-- name    : DirichletTransform.hasDerivAt_integral_carlsonLaplaceKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:09:15.483273+00:00
-- url     : https://prove2.me/theorems/d03bca20-8fe1-4b94-bb17-f06cad5ab985
-- title:
--   Dirichlet Transform: has Deriv At integral carlson Laplace Kernel
-- statement:
--   The Laplace kernel is holomorphic in the decay rate throughout the right half-plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L134-L207
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L134-L207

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

theorem DirichletTransform.hasDerivAt_integral_carlsonLaplaceKernel {a w : ℂ}
    (ha : 0 < a.re) (hw : 0 < w.re) :
    HasDerivAt
      (fun w' => ∫ y : ℝ in Set.Ioi (0 : ℝ),
        (y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w'))
      (∫ y : ℝ in Set.Ioi (0 : ℝ),
        -((y : ℂ) * ((y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w)))) w := by sorry
