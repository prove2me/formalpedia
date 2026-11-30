-- Prove2me | Theorems.hex_9e.hex_dc.Thm_DirichletTransform_TwoVariable_IsRegTContinuation_analyticOnNhd
-- name    : DirichletTransform.TwoVariable.IsRegTContinuation.analyticOnNhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:00:58.489475+00:00
-- url     : https://prove2.me/theorems/9edc680f-f960-5069-a297-152eee632b2d
-- title:
--   Is Reg TContinuation: analytic On Nhd
-- statement:
--   A two-variable regularized T-continuation is entire in its two Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L69-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L69-L71

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
public import Theorems.hex_17.hex_50.Thm_DirichletTransform_IsRegCarlsonContinuation_analyticOnNhd
public import Theorems.hex_97.hex_c3.Thm_DirichletTransform_IsRegCarlsonTContinuation_analyticOnNhd

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.IsRegTContinuation.analyticOnNhd {x y : ℂ} {G : (Fin 2 → ℂ) → ℂ}
    (hG : IsRegTContinuation x y G) : AnalyticOnNhd ℂ G Set.univ := by sorry
