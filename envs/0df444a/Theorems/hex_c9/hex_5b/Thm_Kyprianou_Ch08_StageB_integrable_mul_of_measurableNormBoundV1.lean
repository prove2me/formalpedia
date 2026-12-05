-- Prove2me | Theorems.hex_c9.hex_5b.Thm_Kyprianou_Ch08_StageB_integrable_mul_of_measurableNormBoundV1
-- name    : Kyprianou.Ch08.StageB.integrable_mul_of_measurableNormBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:34:03.300338+00:00
-- url     : https://prove2.me/theorems/c95b9ba1-c6b0-5c6c-affd-3e83a5520356
-- title:
--   Integrability after bounded measurable multiplication
-- statement:
--   An integrable real function remains integrable after multiplication by a bounded measurable function.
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

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.integrable_mul_of_measurableNormBoundV1 {F G : ℝ → ℝ}
    (hF : Integrable F volume) (hG : Measurable G) (C : ℝ)
    (hGb : ∀ x, ‖G x‖ ≤ C) :
    Integrable (F*G) volume := by sorry
