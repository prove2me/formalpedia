-- Prove2me | Theorems.hex_85.hex_8a.Thm_Complex_taylorWithinEval_succ_pred
-- name    : Complex.taylorWithinEval_succ_pred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:19.685018+00:00
-- url     : https://prove2.me/theorems/858a9e11-8406-568e-9e18-4e085627f118
-- title:
--   Complex: taylor Within Eval succ pred
-- statement:
--   The Complex construction uses the taylor Within Eval succ pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L205-L210
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L205-L210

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

theorem Complex.taylorWithinEval_succ_pred {N : ℕ} (hN : 0 < N) (K : ℝ → ℂ) (a x : ℝ) :
    taylorWithinEval K N (Icc (0 : ℝ) a) 0 x =
      taylorWithinEval K (N - 1) (Icc 0 a) 0 x +
        ((N.factorial : ℝ)⁻¹ * x ^ N) • iteratedDerivWithin N K (Icc 0 a) 0 := by sorry
