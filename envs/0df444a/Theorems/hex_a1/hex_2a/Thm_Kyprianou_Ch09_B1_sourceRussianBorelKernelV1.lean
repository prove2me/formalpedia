-- Prove2me | Theorems.hex_a1.hex_2a.Thm_Kyprianou_Ch09_B1_sourceRussianBorelKernelV1
-- name    : Kyprianou.Ch09.B1.sourceRussianBorelKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:21:09.82684+00:00
-- url     : https://prove2.me/theorems/a12a8a35-4e7e-5a3d-954d-3c47215ea974
-- title:
--   Borel occupation kernel for Russian-option drawdown
-- statement:
--   The discounted fresh-path occupation of drawdown above the barrier admits a jointly measurable kernel represented using countable path observations.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.MeasureTheory.Constructions.Pi
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Pointwise
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- A Borel extension of the Russian tail payoff to the raw path product
space. The valid-path set need not be measurable: only countably many
fixed dense samples of a path enter the extended payoff. -/

theorem Kyprianou.Ch09.B1.sourceRussianBorelKernelV1 (z : ℝ) :
    ∃ H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞, Measurable H ∧
      ∀ (f : ℝ≥0 → ℝ) (hf0 : f 0 = 0)
        (hfr : ∀ t, ContinuousWithinAt f (Ici t) t)
        (hfB : ∀ t, BddAbove (f '' Icc 0 t))
        (a t : ℝ),
      let u := Real.toNNReal t
      let M := max a (sSup (f '' Icc 0 u))
      H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0 := by sorry
