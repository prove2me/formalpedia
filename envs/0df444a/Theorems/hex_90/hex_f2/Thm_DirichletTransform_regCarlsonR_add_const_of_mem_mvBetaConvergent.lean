-- Prove2me | Theorems.hex_90.hex_f2.Thm_DirichletTransform_regCarlsonR_add_const_of_mem_mvBetaConvergent
-- name    : DirichletTransform.regCarlsonR_add_const_of_mem_mvBetaConvergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:35.833889+00:00
-- url     : https://prove2.me/theorems/90f2570a-beae-5c77-919a-ce1f4ea6e4b9
-- title:
--   Dirichlet Transform: reg Carlson R add const of mem mv Beta Convergent
-- statement:
--   Carlson's binomial translation formula for R-polynomials on the native convergence
--   domain; this is the polynomial identity in [Carl77, Section 6.4].
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Binomial.lean#L25-L57
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Binomial.lean#L25-L57

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonR_add_const_of_mem_mvBetaConvergent (n : ℕ) (a : ℂ) (z : ι → ℂ)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonR n (fun i => z i + a) b =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℂ) * a ^ (n - m) * regCarlsonR m z b := by sorry
