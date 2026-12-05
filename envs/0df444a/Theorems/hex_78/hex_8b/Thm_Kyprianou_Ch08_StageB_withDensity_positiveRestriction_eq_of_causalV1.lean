-- Prove2me | Theorems.hex_78.hex_8b.Thm_Kyprianou_Ch08_StageB_withDensity_positiveRestriction_eq_of_causalV1
-- name    : Kyprianou.Ch08.StageB.withDensity_positiveRestriction_eq_of_causalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:39:09.461836+00:00
-- url     : https://prove2.me/theorems/788b0ad7-5086-5a54-9182-f9e19b0dbf03
-- title:
--   Positive restriction does not alter a causal density measure
-- statement:
--   Positive restriction does not alter a causal density measure.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.withDensity_positiveRestriction_eq_of_causalV1 (κ : ℝ→ℝ)
    (hκz : ∀ x ≤ 0, κ x = 0) :
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (κ x)) =
      volume.withDensity (fun x => ENNReal.ofReal (κ x)) := by sorry
