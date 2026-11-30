-- Prove2me | Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
-- name    : DirichletTransform.eval_carlsonAffinePolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:33:24.277539+00:00
-- url     : https://prove2.me/theorems/aa28c054-63e7-519d-92c3-40fb33b01f6a
-- title:
--   Dirichlet Transform: eval carlson Affine Polynomial
-- statement:
--   Evaluation of `carlsonAffinePolynomial` gives the corresponding affine form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L42-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L42-L44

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

theorem DirichletTransform.eval_carlsonAffinePolynomial (z x : ι → ℂ) :
    (carlsonAffinePolynomial z).eval x = ∑ i, x i * z i := by sorry
