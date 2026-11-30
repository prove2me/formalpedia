-- Prove2me | Theorems.hex_ba.hex_6f.Thm_DirichletTransform_TwoVariable_regTIntegral_swap
-- name    : DirichletTransform.TwoVariable.regTIntegral_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:06.45266+00:00
-- url     : https://prove2.me/theorems/ba6f5432-c34b-589f-b854-9ab6939cfc7c
-- title:
--   Two Variable: reg TIntegral swap
-- statement:
--   Simultaneously exchanging the parameters and variables leaves the regularized
--   two-variable T-integral unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L54-L61
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L54-L61

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regTIntegral_swap (b₀ b₁ x y : ℂ) :
    regTIntegral b₁ b₀ y x = regTIntegral b₀ b₁ x y := by sorry
