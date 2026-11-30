-- Prove2me | Theorems.hex_d9.hex_3b.Thm_LevyStochCalc_Ito_JumpFormula_measurable_compensatorDriftIntegrand_path
-- name    : LevyStochCalc.Ito.JumpFormula.measurable_compensatorDriftIntegrand_path
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-21T12:47:54.679038+00:00
-- url     : https://prove2.me/theorems/d93b887d-6a35-4218-a061-16010c81f04c
-- title:
--   measurable compensatorDriftIntegrand path
-- statement:
--   The source theorem `LevyStochCalc.Ito.JumpFormula.measurable_compensatorDriftIntegrand_path` is extracted from `LevyStochCalc.Ito.ItoLevyBoundedDerivsSolutionIntegrands`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_cd.hex_1d.Def_LevyStochCalc_Ito_ItoLevyBoundedDerivsSolutionIntegrands_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Admissibility of the derived integrands along a path

The two stochastic integrals of the Itô–Lévy formula at bounded derivatives carry the integrands
`(∇u)ᵀσ` and `u(x + γ) − u(x)` evaluated along a path. For a `C²` state function with bounded
gradient and coefficients that are regular and Lipschitz, each of these is jointly measurable,
progressively measurable in the sense its integral asks for, and of finite energy on every
window; along the path the drift is integrable and the compensator-drift integrand has finite
mark energy, almost surely.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace LevyStochCalc.Ito.JumpFormula

open LevyStochCalc.Ito.Setting LevyStochCalc.Ito.Picard LevyStochCalc.Ito.BigJump
  LevyStochCalc.Probability

universe u v

section DerivedIntegrands

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
  {coeffs : JumpDiffusionCoeffs n d E} {u : ℝ → (Fin n → ℝ) → ℝ}
  {X : ℝ → Ω → Fin n → ℝ}

omit [IsProbabilityMeasure P] [SigmaFinite ν] in

theorem _root_.LevyStochCalc.Ito.JumpFormula.measurable_compensatorDriftIntegrand_path (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hγ : Measurable fun q : ℝ × (Fin n → ℝ) × E => coeffs.γ q.1 q.2.1 q.2.2)
    (hXm : Measurable (Function.uncurry X)) :
    Measurable fun p : Ω × ℝ × E =>
      compensatorDriftIntegrand u coeffs.γ p.2.1 (X p.2.1 p.1) p.2.2 := by sorry
