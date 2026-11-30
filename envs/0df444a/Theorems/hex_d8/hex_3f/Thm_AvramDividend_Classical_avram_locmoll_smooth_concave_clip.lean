-- Prove2me | Theorems.hex_d8.hex_3f.Thm_AvramDividend_Classical_avram_locmoll_smooth_concave_clip
-- name    : AvramDividend.Classical.avram_locmoll_smooth_concave_clip
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:34:22.004514+00:00
-- url     : https://prove2.me/theorems/d83fb615-51ea-4894-875d-46b2db27ef7d
-- title:
--   Smooth concave clipping of a real payoff excess
-- statement:
--   For a nonnegative threshold and positive width there is a twice continuously differentiable concave truncation, equal to the identity below the threshold and constant above the transition strip, with derivative in [0,1] and the concave tangent bound.
-- source:
--   Smooth one-sided convolution of the minimum with a constant; supporting the finite-cap stopped reward bound.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_smooth_concave_clip
    (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧
      (∀ t, 0 ≤ deriv φ t ∧ deriv φ t ≤ 1) ∧
      (∀ t, iteratedDeriv 2 φ t ≤ 0) ∧
      (∀ u v, φ v - φ u ≤ deriv φ u * (v-u)) ∧
      (∀ t ≤ A, φ t = t) ∧
      (∃ B, ∀ t ≥ A+ε, φ t = B) ∧
      (∀ t, min t A ≤ φ t ∧ φ t ≤ min t (A+ε)) := by sorry
