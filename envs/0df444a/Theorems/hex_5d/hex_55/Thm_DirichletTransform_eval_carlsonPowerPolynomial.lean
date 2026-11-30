-- Prove2me | Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
-- name    : DirichletTransform.eval_carlsonPowerPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:33:37.345917+00:00
-- url     : https://prove2.me/theorems/5d55437e-3a2c-4c47-8d6f-baf88b976fe4
-- title:
--   Dirichlet Transform: eval carlson Power Polynomial
-- statement:
--   Evaluation of `carlsonPowerPolynomial` gives the corresponding power of the affine form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L51-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L51-L54

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.eval_carlsonPowerPolynomial (n : ℕ) (z : ι → ℂ) (u : ι → ℝ) :
    (carlsonPowerPolynomial n z).eval (fun i ↦ (u i : ℂ)) =
      carlsonAffineForm z u ^ n := by sorry
