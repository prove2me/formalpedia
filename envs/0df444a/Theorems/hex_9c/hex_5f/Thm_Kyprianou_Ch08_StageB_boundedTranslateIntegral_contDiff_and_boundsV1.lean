-- Prove2me | Theorems.hex_9c.hex_5f.Thm_Kyprianou_Ch08_StageB_boundedTranslateIntegral_contDiff_and_boundsV1
-- name    : Kyprianou.Ch08.StageB.boundedTranslateIntegral_contDiff_and_boundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:34:56.961388+00:00
-- url     : https://prove2.me/theorems/9c5f34f6-802c-50c1-bc8b-f5a8644e312b
-- title:
--   Differentiation and derivative bounds for a translated convolution
-- statement:
--   A convolution against an integrable kernel preserves every finite order of continuous bounded derivatives, and every derivative bound is multiplied by the kernel L1 norm.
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
import Theorems.hex_35.hex_0d.Thm_Kyprianou_Ch08_StageB_boundedTranslateIntegral_propertiesV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.boundedTranslateIntegral_contDiff_and_boundsV1 (H f : ℝ → ℝ) (n : ℕ) (C : ℕ → ℝ)
    (hH : Integrable H volume) (hHm : Measurable H)
    (hf : ContDiff ℝ n f) (hC : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ C j) :
    ContDiff ℝ n (boundedTranslateIntegralV1 H f) ∧
    ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (boundedTranslateIntegralV1 H f) x‖ ≤
      (∫ t : ℝ, ‖H t‖) * C j := by sorry
