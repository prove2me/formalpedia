-- Prove2me | Theorems.hex_99.hex_51.Thm_Kyprianou_Ch08_StageB_causalLocalizedIntegralEquationV1
-- name    : Kyprianou.Ch08.StageB.causalLocalizedIntegralEquationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:35:29.029354+00:00
-- url     : https://prove2.me/theorems/9951b753-b060-57d9-8eed-c5c68cdf7d4d
-- title:
--   Localizing a causal convolution equation into a bounded fixed point
-- statement:
--   A positive-support cutoff rewrites a local causal convolution equation as a truncated convolution fixed point, with a forcing term consisting of the original forcing, the cutoff commutator and a smooth separated-kernel term.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Theorems.hex_c9.hex_5b.Thm_Kyprianou_Ch08_StageB_integrable_mul_of_measurableNormBoundV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.causalLocalizedIntegralEquationV1 (x₀ : ℝ) (hx₀ : 0 < x₀)
    (D : PositiveRegularityCutoffsV1 x₀) (H u F : ℝ → ℝ)
    (hH : Integrable H volume) (hu : Integrable u volume)
    (hHz : ∀ t ≤ 0, H t = 0) (huz : ∀ t ≤ 0, u t = 0)
    (hχBd : ∃ C : ℝ, ∀ x, ‖D.χ x‖ ≤ C)
    (hLoc : Continuous (D.η*u)) (hLocBd : ∃ C : ℝ, ∀ x, ‖(D.η*u) x‖ ≤ C)
    (hFar : Continuous (D.η*(D.β*H))) (hFarBd : ∃ C : ℝ, ∀ x, ‖(D.η*(D.β*H)) x‖ ≤ C)
    (hCut : Continuous (D.χ*u)) (hCutBd : ∃ C : ℝ, ∀ x, ‖(D.χ*u) x‖ ≤ C)
    (hEq : u = F + boundedTranslateIntegralV1 H u) :
    let S := D.β * H
    let Far := D.η * S
    let U := D.η * u
    let Tail := u-U
    let G := D.χ * F + shiftCommutatorV1 S D.χ U + D.χ * boundedTranslateIntegralV1 Far Tail
    D.χ * u = G + boundedTranslateIntegralV1 S (D.χ * u) := by sorry
