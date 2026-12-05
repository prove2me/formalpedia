-- Prove2me | Theorems.hex_88.hex_81.Thm_Kyprianou_Ch08_StageB_positiveCumulative_hasDerivAtV1
-- name    : Kyprianou.Ch08.StageB.positiveCumulative_hasDerivAtV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:39:34.237557+00:00
-- url     : https://prove2.me/theorems/88818c7f-6047-5cb7-bded-377eeb99bd65
-- title:
--   Derivative of a continuous integral density away from zero
-- statement:
--   Derivative of a continuous integral density away from zero.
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

theorem Kyprianou.Ch08.StageB.positiveCumulative_hasDerivAtV1 (U R : ℝ → ℝ) (c : ℝ)
    (hRmeas : Measurable R) (hRc : ContinuousOn R (Ioi (0 : ℝ)))
    (hRI : ∀ x > 0, IntervalIntegrable R volume 0 x)
    (hU : ∀ x > 0, U x = c + ∫ y in (0 : ℝ)..x, R y) :
    ∀ x > 0, HasDerivAt U (R x) x := by sorry
