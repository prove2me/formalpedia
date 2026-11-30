-- Prove2me | Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
-- name    : DirichletTransform.TwoVariable.pair_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:18.019658+00:00
-- url     : https://prove2.me/theorems/9d2c72d3-9002-591c-8d86-a52c97c4628d
-- title:
--   Two Variable: pair zero
-- statement:
--   The zeroth entry of a pair is its first argument.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Basic.lean#L20-L20
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Basic.lean#L20-L20

module
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Matrix
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.pair_zero (x y : ℂ) : pair x y 0 = x := by sorry

attribute [defeq] DirichletTransform.TwoVariable.pair_zero
