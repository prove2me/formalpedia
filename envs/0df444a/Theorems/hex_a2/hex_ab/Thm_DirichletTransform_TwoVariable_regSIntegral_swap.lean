-- Prove2me | Theorems.hex_a2.hex_ab.Thm_DirichletTransform_TwoVariable_regSIntegral_swap
-- name    : DirichletTransform.TwoVariable.regSIntegral_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:16:28.350143+00:00
-- url     : https://prove2.me/theorems/a2abc667-3b41-5a57-93d5-f2019b4418a9
-- title:
--   Two Variable: reg SIntegral swap
-- statement:
--   Simultaneously exchanging the two parameters and variables leaves the native
--   regularized S-integral unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean#L25-L32
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean#L25-L32

module
public import Definitions.hex_e8.hex_e3.Def_Carlson_TwoVariable_S_Basic
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
public import Definitions.hex_05.hex_a9.Def_Carlson_TwoVariable_S
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regSIntegral_swap (b₀ b₁ z₀ z₁ : ℂ) :
    regSIntegral b₁ b₀ z₁ z₀ = regSIntegral b₀ b₁ z₀ z₁ := by sorry
