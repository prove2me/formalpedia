-- Prove2me | Theorems.hex_5b.hex_50.Thm_DirichletTransform_TwoVariable_IsRegEqualRContinuation_unique
-- name    : DirichletTransform.TwoVariable.IsRegEqualRContinuation.unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:09:03.104882+00:00
-- url     : https://prove2.me/theorems/5b506c67-19da-5b25-bbbe-6caa16139ea9
-- title:
--   Is Reg Equal RContinuation: unique
-- statement:
--   Native agreement uniquely determines the entire equal-parameter regularization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L34-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L34-L39

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.IsRegEqualRContinuation.unique {t x y : ℂ} {F G : ℂ → ℂ}
    (hF : IsRegEqualRContinuation t x y F) (hG : IsRegEqualRContinuation t x y G) : F = G := by sorry
