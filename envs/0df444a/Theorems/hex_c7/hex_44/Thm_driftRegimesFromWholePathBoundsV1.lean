-- Prove2me | Theorems.hex_c7.hex_44.Thm_driftRegimesFromWholePathBoundsV1
-- name    : driftRegimesFromWholePathBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:18:23.874543+00:00
-- url     : https://prove2.me/theorems/c7448810-7e40-5612-adf6-fad689c12498
-- title:
--   Drift and oscillation from bounds on the whole path
-- statement:
--   For a nondegenerate Chapter 7 Lévy law, upper-bounded paths almost surely imply negative drift, an almost surely unbounded upper range and positive probability of a lower bound imply positive drift, and almost sure unboundedness on both sides implies oscillation.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.3

import Theorems.hex_b1.hex_9f.Thm_Kyprianou_Ch07_driftingOscillatingIntegralTrichotomy
import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem driftRegimesFromWholePathBoundsV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hNot : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w)) :
    let U (w : Omega) := BddAbove (range (fun t => X t w))
    let D (w : Omega) := BddBelow (range (fun t => X t w))
    ((∀ᵐ w ∂P, U w) → DriftsToNegInfinity P X) ∧
      ((∀ᵐ w ∂P, ¬ U w) → 0 < P {w | D w} → DriftsToPosInfinity P X) ∧
      ((∀ᵐ w ∂P, ¬ U w) → (∀ᵐ w ∂P, ¬ D w) → OscillatesAtInfinity P X) := by sorry
