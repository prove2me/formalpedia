-- Prove2me | Theorems.hex_8a.hex_c3.Thm_Differentiable_analyticOnNhd_finiteDimensional
-- name    : Differentiable.analyticOnNhd_finiteDimensional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:58.855642+00:00
-- url     : https://prove2.me/theorems/8ac319eb-d7f3-542c-8376-2b4fcbc3362a
-- title:
--   Differentiable: analytic On Nhd finite Dimensional
-- statement:
--   An everywhere complex-differentiable map on a finite-dimensional space is entire.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L97-L99
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L97-L99

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_e3.hex_51.Def_SeveralComplexVariables_Osgood
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
set_option autoImplicit true
@[expose] public section
public section
open Set
open scoped Classical
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem Differentiable.analyticOnNhd_finiteDimensional {f : E → F}
    (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f Set.univ := by sorry
