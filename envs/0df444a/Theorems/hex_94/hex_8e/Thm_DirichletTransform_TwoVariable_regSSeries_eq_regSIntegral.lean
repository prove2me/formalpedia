-- Prove2me | Theorems.hex_94.hex_8e.Thm_DirichletTransform_TwoVariable_regSSeries_eq_regSIntegral
-- name    : DirichletTransform.TwoVariable.regSSeries_eq_regSIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:10.321389+00:00
-- url     : https://prove2.me/theorems/948ee02a-14aa-4d9c-8941-87cc7e98e4a5
-- title:
--   Two Variable: reg SSeries eq reg SIntegral
-- statement:
--   On the native convergence region, the two-variable S-series agrees with its Dirichlet
--   integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean#L18-L21
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean#L18-L21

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

theorem DirichletTransform.TwoVariable.regSSeries_eq_regSIntegral (b₀ b₁ z₀ z₁ : ℂ)
    (hb : pair b₀ b₁ ∈ mvBetaConvergent) :
    regSSeries b₀ b₁ z₀ z₁ = regSIntegral b₀ b₁ z₀ z₁ := by sorry
