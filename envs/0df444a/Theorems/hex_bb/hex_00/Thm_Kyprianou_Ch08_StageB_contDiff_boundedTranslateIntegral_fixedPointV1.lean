-- Prove2me | Theorems.hex_bb.hex_00.Thm_Kyprianou_Ch08_StageB_contDiff_boundedTranslateIntegral_fixedPointV1
-- name    : Kyprianou.Ch08.StageB.contDiff_boundedTranslateIntegral_fixedPointV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:09.475168+00:00
-- url     : https://prove2.me/theorems/bb00d2f6-a4a7-57c1-b918-8e02b40ab732
-- title:
--   Smoothness for a bounded causal convolution fixed point
-- statement:
--   A continuous bounded solution of an additive integral equation with kernel L1 norm less than one has the same finite smoothness as the forcing when all forcing derivatives through that order are bounded.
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
import Theorems.hex_16.hex_d5.Thm_Kyprianou_Ch08_StageB_continuousBoundedFixedPoint_contDiffV1
import Theorems.hex_9c.hex_5f.Thm_Kyprianou_Ch08_StageB_boundedTranslateIntegral_contDiff_and_boundsV1
import Theorems.hex_35.hex_0d.Thm_Kyprianou_Ch08_StageB_boundedTranslateIntegral_propertiesV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.contDiff_boundedTranslateIntegral_fixedPointV1 (H g v : ℝ → ℝ) (n : ℕ) (M : ℝ) (C : ℕ → ℝ)
    (hH : Integrable H volume) (hHm : Measurable H) (hHmass : (∫ x : ℝ, ‖H x‖) < 1)
    (hvc : Continuous v) (hvb : ∀ x, ‖v x‖ ≤ M)
    (hg : ContDiff ℝ n g) (hgb : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j g x‖ ≤ C j)
    (hfix : v = g + boundedTranslateIntegralV1 H v) :
    ContDiff ℝ n v := by sorry
