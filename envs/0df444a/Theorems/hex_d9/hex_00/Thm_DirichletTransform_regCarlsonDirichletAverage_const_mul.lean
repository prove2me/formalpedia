-- Prove2me | Theorems.hex_d9.hex_00.Thm_DirichletTransform_regCarlsonDirichletAverage_const_mul
-- name    : DirichletTransform.regCarlsonDirichletAverage_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:15.798344+00:00
-- url     : https://prove2.me/theorems/d90045e0-ef74-4d02-b653-f5b64acdc189
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average const mul
-- statement:
--   A complex scalar can be pulled through a regularized Carlson average.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L196-L200
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L196-L200

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonDirichletAverage_const_mul (b z : ι → ℂ) (c : ℂ) (f : ℂ → ℂ) :
    regCarlsonDirichletAverage b z (fun w => c * f w) =
      c * regCarlsonDirichletAverage b z f := by sorry
