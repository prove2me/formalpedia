-- Prove2me | Theorems.hex_94.hex_cc.Thm_DirichletTransform_regCarlsonDirichletAverage_pow
-- name    : DirichletTransform.regCarlsonDirichletAverage_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:35.660557+00:00
-- url     : https://prove2.me/theorems/94ccad86-f22b-434c-8320-caced8d45b5a
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average pow
-- statement:
--   On the ordinary convergence region, the regularized Carlson polynomial agrees with the
--   native Dirichlet average of the corresponding power.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L27-L36
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L27-L36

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

theorem DirichletTransform.regCarlsonDirichletAverage_pow (n : ℕ) (z : ι → ℂ)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonDirichletAverage b z (fun w ↦ w ^ n) = regCarlsonR n z b := by sorry
