-- Prove2me | Theorems.hex_c4.hex_9d.Thm_DirichletTransform_hasDerivAt_carlsonRPolynomialNumerator_update_succ
-- name    : DirichletTransform.hasDerivAt_carlsonRPolynomialNumerator_update_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:08.387471+00:00
-- url     : https://prove2.me/theorems/c49de2d2-8a69-5b43-826b-d3da9dda7a93
-- title:
--   Dirichlet Transform: has Deriv At carlson RPolynomial Numerator update succ
-- statement:
--   Derivative form of the coordinate differentiation identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Differential.lean#L133-L145
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Differential.lean#L133-L145

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_carlsonRPolynomialNumerator_update_succ
    (n : ℕ) (i : ι) (b z : ι → ℂ) :
    HasDerivAt (fun w => carlsonRPolynomialNumerator (n + 1) b (Function.update z i w))
      ((n + 1 : ℂ) * b i * carlsonRPolynomialNumerator n (addDirichletUnit b i) z) (z i) := by sorry
