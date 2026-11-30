-- Prove2me | Theorems.hex_5b.hex_a7.Thm_DirichletTransform_TwoVariable_regSSeries_add_const
-- name    : DirichletTransform.TwoVariable.regSSeries_add_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:37.077563+00:00
-- url     : https://prove2.me/theorems/5ba7dec7-329b-5cac-a6c1-8ce8394606af
-- title:
--   Two Variable: reg SSeries add const
-- statement:
--   Translating both variables gives the global exponential translation formula for the
--   analytically continued two-variable S-series.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean#L36-L42
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean#L36-L42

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

theorem DirichletTransform.TwoVariable.regSSeries_add_const (b₀ b₁ z₀ z₁ a : ℂ) :
    regSSeries b₀ b₁ (z₀ + a) (z₁ + a) =
      exp a * regSSeries b₀ b₁ z₀ z₁ := by sorry
