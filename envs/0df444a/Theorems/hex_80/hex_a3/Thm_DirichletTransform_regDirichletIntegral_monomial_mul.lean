-- Prove2me | Theorems.hex_80.hex_a3.Thm_DirichletTransform_regDirichletIntegral_monomial_mul
-- name    : DirichletTransform.regDirichletIntegral_monomial_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:49.886844+00:00
-- url     : https://prove2.me/theorems/80a35211-0100-4c5b-a607-56824a208d57
-- title:
--   Dirichlet Transform: reg Dirichlet Integral monomial mul
-- statement:
--   Multiplying an integrand by a monomial shifts its Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L53-L109
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L53-L109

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

theorem DirichletTransform.regDirichletIntegral_monomial_mul
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (m : ι → ℕ) (f : (ι → ℝ) → ℂ) :
    regDirichletIntegral b (fun u ↦ (∏ i, (u i : ℂ) ^ m i) * f u) =
      mvPochhammer b m * regDirichletIntegral (fun i ↦ b i + m i) f := by sorry
