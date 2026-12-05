-- Prove2me | Theorems.hex_69.hex_9b.Thm_Kyprianou_Ch08_StageB_causalWeightedBV_continuousAt_zeroV1
-- name    : Kyprianou.Ch08.StageB.causalWeightedBV_continuousAt_zeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:38:10.152786+00:00
-- url     : https://prove2.me/theorems/699b609b-90eb-597d-81f1-ac829f58080c
-- title:
--   Weighted origin continuity of an integrable causal kernel
-- statement:
--   If a causal integrable kernel has bounded variation after multiplication by the argument, its weighted value tends to zero at the origin.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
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

theorem Kyprianou.Ch08.StageB.causalWeightedBV_continuousAt_zeroV1 (H : ℝ → ℝ) (hH : Integrable H volume)
    (hz : ∀ x ≤ 0, H x = 0)
    (hBV : BoundedVariationOn (fun x : ℝ => x * H x) univ) :
    ContinuousAt (fun x : ℝ => x * H x) 0 := by sorry
