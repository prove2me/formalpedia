-- Prove2me | Theorems.hex_d0.hex_8e.Thm_DirichletTransform_hasDerivAt_carlsonCauchyKernel
-- name    : DirichletTransform.hasDerivAt_carlsonCauchyKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:23:52.958302+00:00
-- url     : https://prove2.me/theorems/d08ecf9a-5a72-5e1e-ba3b-f81c05365300
-- title:
--   Dirichlet Transform: has Deriv At carlson Cauchy Kernel
-- statement:
--   Differentiation raises the order of the integer resolvent kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L92-L103
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L92-L103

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

theorem DirichletTransform.hasDerivAt_carlsonCauchyKernel (n : ℕ) (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι)
    {s : ℂ} (hs : s ∈ (convexHull ℝ (Set.range z))ᶜ) :
    HasDerivAt (carlsonCauchyKernel n z u)
      (-((n : ℂ) + 1) * carlsonCauchyKernel (n + 1) z u s) s := by sorry
