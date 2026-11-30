-- Prove2me | Theorems.hex_4a.hex_3e.Thm_DirichletTransform_carlsonEulerPoissonOperator_const_mul
-- name    : DirichletTransform.carlsonEulerPoissonOperator_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:55.241747+00:00
-- url     : https://prove2.me/theorems/4a3ef098-2961-4880-a389-9907b919b4ed
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator const mul
-- statement:
--   The Euler--Poisson operator commutes with multiplication of the dependent function by
--   a constant.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L221-L227
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L221-L227

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.carlsonEulerPoissonOperator_const_mul (c : ℂ) (i j : ι) (b z : ι → ℂ)
    (G : (ι → ℂ) → ℂ) :
    carlsonEulerPoissonOperator i j b z (fun w => c * G w) =
      c * carlsonEulerPoissonOperator i j b z G := by sorry
