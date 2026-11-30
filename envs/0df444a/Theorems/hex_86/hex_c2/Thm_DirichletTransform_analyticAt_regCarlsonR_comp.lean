-- Prove2me | Theorems.hex_86.hex_c2.Thm_DirichletTransform_analyticAt_regCarlsonR_comp
-- name    : DirichletTransform.analyticAt_regCarlsonR_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:37.717704+00:00
-- url     : https://prove2.me/theorems/86c28ccc-5328-407c-8e31-e990db9bd570
-- title:
--   Dirichlet Transform: analytic At reg Carlson R comp
-- statement:
--   Regularized Carlson polynomials preserve analytic dependence jointly in
--   their nodes and Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L266-L283
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L266-L283

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticAt_regCarlsonR_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {b z : E → ι → ℂ}
    (hb : ∀ i, AnalyticAt ℂ (fun y => b y i) x)
    (hz : ∀ i, AnalyticAt ℂ (fun y => z y i) x) (n : ℕ) :
    AnalyticAt ℂ (fun y => regCarlsonR n (z y) (b y)) x := by sorry
