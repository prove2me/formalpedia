-- Prove2me | Theorems.hex_bd.hex_ca.Thm_differentiableOn_iff_analyticOnNhd_finiteDimensional
-- name    : differentiableOn_iff_analyticOnNhd_finiteDimensional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:56.987628+00:00
-- url     : https://prove2.me/theorems/bdca1f58-5c37-525e-b34c-4c8e6e7ec1f0
-- title:
--   differentiable On iff analytic On Nhd finite Dimensional: differentiable On iff analytic On Nhd finite Dimensional
-- statement:
--   On an open finite-dimensional domain, holomorphy may be expressed using either
--   complex Fréchet differentiability or Mathlib's analytic predicate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L92-L94
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L92-L94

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

theorem differentiableOn_iff_analyticOnNhd_finiteDimensional {U : Set E} {f : E → F}
    (hU : IsOpen U) : DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U := by sorry
