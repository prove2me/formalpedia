-- Prove2me | Theorems.hex_7b.hex_0b.Thm_DirichletTransform_TwoVariable_regRIntegral_smul_of_pos
-- name    : DirichletTransform.TwoVariable.regRIntegral_smul_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:10:30.641059+00:00
-- url     : https://prove2.me/theorems/7b0bc8b7-81ed-5d36-95b5-11615be4a48c
-- title:
--   Two Variable: reg RIntegral smul of pos
-- statement:
--   Positive-real homogeneity of the native regularized two-variable R-integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L35-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L35-L43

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

theorem DirichletTransform.TwoVariable.regRIntegral_smul_of_pos (t b₀ b₁ x y : ℂ) {a : ℝ} (ha : 0 < a)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regRIntegral t b₀ b₁ ((a : ℂ) * x) ((a : ℂ) * y) =
      (a : ℂ) ^ t * regRIntegral t b₀ b₁ x y := by sorry
