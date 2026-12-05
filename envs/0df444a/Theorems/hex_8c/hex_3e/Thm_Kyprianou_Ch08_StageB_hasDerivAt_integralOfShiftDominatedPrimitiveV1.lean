-- Prove2me | Theorems.hex_8c.hex_3e.Thm_Kyprianou_Ch08_StageB_hasDerivAt_integralOfShiftDominatedPrimitiveV1
-- name    : Kyprianou.Ch08.StageB.hasDerivAt_integralOfShiftDominatedPrimitiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:29:16.735347+00:00
-- url     : https://prove2.me/theorems/8c3e5aa8-fa56-55f4-80b3-e8624c9fad28
-- title:
--   Differentiation of an integral with an integrable translated majorant
-- statement:
--   A parameterized integral can be differentiated when its integrand has an interval primitive identity, the derivative has an integrable translated majorant, and the integral of the derivative is continuous.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Function intervalIntegral
open scoped Topology

theorem Kyprianou.Ch08.StageB.hasDerivAt_integralOfShiftDominatedPrimitiveV1 (P D : ℝ → ℝ → ℝ) (A B : ℝ → ℝ)
    (hP : ∀ x, Integrable (P x) volume)
    (hD : Measurable (uncurry D)) (hBm : Measurable B) (hBi : Integrable B volume)
    (hDom : ∀ x y, ‖D x y‖ ≤ B (x-y))
    (hFTC : ∀ a b y, a ≤ b → (∫ s in a..b, D s y) = P b y - P a y)
    (hAc : Continuous A) (hA : ∀ x, A x = ∫ y : ℝ, D x y) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∫ y : ℝ, P z y) (A x) x := by sorry
