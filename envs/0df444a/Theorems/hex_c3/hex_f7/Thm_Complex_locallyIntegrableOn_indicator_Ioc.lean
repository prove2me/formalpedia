-- Prove2me | Theorems.hex_c3.hex_f7.Thm_Complex_locallyIntegrableOn_indicator_Ioc
-- name    : Complex.locallyIntegrableOn_indicator_Ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:23.163704+00:00
-- url     : https://prove2.me/theorems/c3f790eb-9fea-5695-b02c-258718f1be44
-- title:
--   Complex: locally Integrable On indicator Ioc
-- statement:
--   Zero extension of a continuous integrand on `[0, a]` is locally integrable on `(0, ∞)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L318-L325
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L318-L325

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex

theorem Complex.locallyIntegrableOn_indicator_Ioc {a : ℝ} {K : ℝ → ℂ}
    (hK : ContinuousOn K (Icc 0 a)) :
    LocallyIntegrableOn (Set.indicator (Ioc (0 : ℝ) a) K) (Ioi 0) := by sorry
