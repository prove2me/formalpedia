-- Prove2me | Theorems.hex_79.hex_18.Thm_DirichletTransform_TwoVariable_regRIntegral_natCast
-- name    : DirichletTransform.TwoVariable.regRIntegral_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:08.638134+00:00
-- url     : https://prove2.me/theorems/791875b8-db4e-5cc6-931f-fd63e4430395
-- title:
--   Two Variable: reg RIntegral nat Cast
-- statement:
--   The two-variable integral at a natural exponent agrees with the Carlson polynomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L17-L20
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L17-L20

module
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regRIntegral_natCast (n : ℕ) (b₀ b₁ z₀ z₁ : ℂ)
    (hb : pair b₀ b₁ ∈ mvBetaConvergent) :
    regRIntegral n b₀ b₁ z₀ z₁ = regRPolynomial n b₀ b₁ z₀ z₁ := by sorry
