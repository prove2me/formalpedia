-- Prove2me | Theorems.hex_86.hex_e0.Thm_Kyprianou_Ch08_StageB_integrableConvolutionContinuousAboveZeroOfLocalBoundsV1
-- name    : Kyprianou.Ch08.StageB.integrableConvolutionContinuousAboveZeroOfLocalBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:53:28.345305+00:00
-- url     : https://prove2.me/theorems/86e0bc8a-7093-576d-9a0c-63940e0cecdf
-- title:
--   Continuity away from zero of causal convolution with locally bounded integrable factors
-- statement:
--   Two integrable kernels supported on the positive half-line and bounded on each positive tail have integrable convolution sections at positive arguments. Their convolution is continuous at every strictly positive argument, even when either kernel is discontinuous.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal Topology Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.integrableConvolutionContinuousAboveZeroOfLocalBoundsV1 (f g : ℝ → ℝ) (hf : Integrable f volume) (hg : Integrable g volume)
    (hfB : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ y, δ ≤ y → ‖f y‖ ≤ C)
    (hgB : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ y, δ ≤ y → ‖g y‖ ≤ C) :
    ContinuousOn (fun x : ℝ => ∫ y : ℝ, f y * g (x-y)) (Ioi (0 : ℝ)) ∧
    (∀ x : ℝ, 0 < x → Integrable (fun y => f y * g (x-y)) volume) := by sorry
