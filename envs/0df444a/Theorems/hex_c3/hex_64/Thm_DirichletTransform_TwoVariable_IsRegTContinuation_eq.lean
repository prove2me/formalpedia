-- Prove2me | Theorems.hex_c3.hex_64.Thm_DirichletTransform_TwoVariable_IsRegTContinuation_eq
-- name    : DirichletTransform.TwoVariable.IsRegTContinuation.eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:49.328147+00:00
-- url     : https://prove2.me/theorems/c3649bd9-4e04-5bd8-9e26-d24571b835c6
-- title:
--   Is Reg TContinuation: eq
-- statement:
--   The entire regularized two-variable T-continuation is unique.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L80-L82
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L80-L82

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq
public import Theorems.hex_d8.hex_22.Thm_DirichletTransform_IsRegCarlsonTContinuation_eq

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.IsRegTContinuation.eq {x y : ℂ} {G H : (Fin 2 → ℂ) → ℂ}
    (hG : IsRegTContinuation x y G) (hH : IsRegTContinuation x y H) : G = H := by sorry
