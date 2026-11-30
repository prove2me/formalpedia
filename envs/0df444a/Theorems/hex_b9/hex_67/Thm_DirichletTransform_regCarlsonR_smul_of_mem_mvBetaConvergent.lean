-- Prove2me | Theorems.hex_b9.hex_67.Thm_DirichletTransform_regCarlsonR_smul_of_mem_mvBetaConvergent
-- name    : DirichletTransform.regCarlsonR_smul_of_mem_mvBetaConvergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:29:39.625244+00:00
-- url     : https://prove2.me/theorems/b967e961-680e-4fea-af19-e11c57c60efd
-- title:
--   Dirichlet Transform: reg Carlson R smul of mem mv Beta Convergent
-- statement:
--   Carlson's degree-`n` regularized R-polynomial is homogeneous in its variables on the
--   native convergence domain.  This is the homogeneous-polynomial observation following
--   Definition 5.7-1.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L74-L90
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L74-L90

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

theorem DirichletTransform.regCarlsonR_smul_of_mem_mvBetaConvergent (n : ℕ) (a : ℂ) (z : ι → ℂ)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonR n (fun i => a * z i) b = a ^ n * regCarlsonR n z b := by sorry
