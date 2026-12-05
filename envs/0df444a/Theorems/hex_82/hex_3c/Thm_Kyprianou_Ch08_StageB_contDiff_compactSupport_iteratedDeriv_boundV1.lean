-- Prove2me | Theorems.hex_82.hex_3c.Thm_Kyprianou_Ch08_StageB_contDiff_compactSupport_iteratedDeriv_boundV1
-- name    : Kyprianou.Ch08.StageB.contDiff_compactSupport_iteratedDeriv_boundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:33:39.08031+00:00
-- url     : https://prove2.me/theorems/823c7e1a-3d23-51d5-a459-1bd4262eff84
-- title:
--   Uniform bounds on finitely many derivatives of a smooth compactly supported function
-- statement:
--   All derivatives up to a given finite order of a suitably smooth compactly supported function admit a common supremum norm bound.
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

theorem Kyprianou.Ch08.StageB.contDiff_compactSupport_iteratedDeriv_boundV1 (f : ℝ → ℝ) (n : ℕ)
    (hf : ContDiff ℝ n f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ C := by sorry
