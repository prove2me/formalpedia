-- Prove2me | Theorems.hex_84.hex_c7.Thm_differentiableOn_iff_analyticOnNhd_pi
-- name    : differentiableOn_iff_analyticOnNhd_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:51.125693+00:00
-- url     : https://prove2.me/theorems/84c73c82-a197-5882-ae5d-2bace15f0cd5
-- title:
--   differentiable On iff analytic On Nhd pi: differentiable On iff analytic On Nhd pi
-- statement:
--   On an open subset of a finite complex coordinate space, complex Fréchet differentiability
--   and analyticity are equivalent.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L66-L68
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L66-L68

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
variable {ι F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem differentiableOn_iff_analyticOnNhd_pi {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hU : IsOpen U) : DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U := by sorry
