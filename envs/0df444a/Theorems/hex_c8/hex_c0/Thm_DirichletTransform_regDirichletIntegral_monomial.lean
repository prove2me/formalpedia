-- Prove2me | Theorems.hex_c8.hex_c0.Thm_DirichletTransform_regDirichletIntegral_monomial
-- name    : DirichletTransform.regDirichletIntegral_monomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:23:47.019059+00:00
-- url     : https://prove2.me/theorems/c8c02970-9f3e-519b-968c-444416cd255e
-- title:
--   Dirichlet Transform: reg Dirichlet Integral monomial
-- statement:
--   On its domain of definition the regularized integral of a monomial equals its
--   explicit Pochhammer--Gamma transform.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L113-L123
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L113-L123

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regDirichletIntegral_monomial
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (m : ι → ℕ) :
    regDirichletIntegral b (fun u : ι → ℝ ↦ ∏ i, (u i : ℂ) ^ m i) =
      regDirichletMonomialTransform m b := by sorry
