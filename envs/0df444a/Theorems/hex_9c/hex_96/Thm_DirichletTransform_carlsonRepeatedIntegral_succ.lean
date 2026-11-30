-- Prove2me | Theorems.hex_9c.hex_96.Thm_DirichletTransform_carlsonRepeatedIntegral_succ
-- name    : DirichletTransform.carlsonRepeatedIntegral_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:02:05.189566+00:00
-- url     : https://prove2.me/theorems/9c96309c-8dcd-52ed-981b-74bad2b8d6d8
-- title:
--   Dirichlet Transform: carlson Repeated Integral succ
-- statement:
--   The successor step for Carlson's repeated integration operator.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L394-L396
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L394-L396

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRepeatedIntegral_succ (n : ℕ) (a : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    carlsonRepeatedIntegral (n + 1) a f x =
      carlsonSegmentIntegral a x (carlsonRepeatedIntegral n a f) := by sorry

attribute [defeq] DirichletTransform.carlsonRepeatedIntegral_succ
