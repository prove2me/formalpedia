-- Prove2me | Theorems.hex_57.hex_4e.Thm_DirichletTransform_carlsonPowerPolynomial_smul
-- name    : DirichletTransform.carlsonPowerPolynomial_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:50.848396+00:00
-- url     : https://prove2.me/theorems/574e176b-96dc-54ac-9c24-7f29e2f64510
-- title:
--   Dirichlet Transform: carlson Power Polynomial smul
-- statement:
--   The multivariate polynomial kernel defining the Carlson polynomial is homogeneous in its
--   Carlson variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L51-L61
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L51-L61

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonPowerPolynomial_smul (n : ℕ) (a : ℂ) (z : ι → ℂ) :
    carlsonPowerPolynomial n (fun i ↦ a * z i) =
      MvPolynomial.C (a ^ n) * carlsonPowerPolynomial n z := by sorry
