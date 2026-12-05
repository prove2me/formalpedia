-- Prove2me | Theorems.hex_59.hex_5f.Thm_Kyprianou_Ch08_StageB_causalCommutator_hasContinuousDerivV1
-- name    : Kyprianou.Ch08.StageB.causalCommutator_hasContinuousDerivV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:30:57.438575+00:00
-- url     : https://prove2.me/theorems/595f03b1-bc1d-5b48-9eda-ecccc35196ad
-- title:
--   Smooth local cutoff gains one derivative in a causal convolution commutator
-- statement:
--   A causal integrable kernel may be singular at zero. If its argument-weighted derivative is integrable and its argument-weighted value tends continuously to zero there, a smooth bounded cutoff makes the convolution commutator continuously differentiable against bounded continuous input.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_8c.hex_3e.Thm_Kyprianou_Ch08_StageB_hasDerivAt_integralOfShiftDominatedPrimitiveV1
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


open Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.causalCommutator_hasContinuousDerivV1 (H χ χ' u : ℝ → ℝ) (L C C' M : ℝ)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hH : Integrable H volume) (hHm : Measurable H)
    (hHz : ∀ z ≤ 0, H z = 0)
    (hHd : DifferentiableOn ℝ H (Ioi (0 : ℝ)))
    (hWeighted : ContinuousAt (fun x : ℝ => x * H x) 0)
    (hWI : Integrable (fun x : ℝ => x * deriv H x) volume)
    (hχ : ∀ x, HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    (hLip : ∀ x z, ‖χ x - χ z‖ ≤ L * ‖x-z‖)
    (hχbd : ∀ x, ‖χ x‖ ≤ C) (hχ'bd : ∀ x, ‖χ' x‖ ≤ C')
    (huc : Continuous u) (hubd : ∀ x, ‖u x‖ ≤ M) :
    ContDiff ℝ 1 (fun x : ℝ => ∫ y : ℝ, H (x-y) * (χ x-χ y) * u y) := by sorry
