-- Prove2me | Theorems.hex_a9.hex_9b.Thm_maximalRenewalHarmonicValuePropagatesAlongSupportV1
-- name    : maximalRenewalHarmonicValuePropagatesAlongSupportV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:35:10.101812+00:00
-- url     : https://prove2.me/theorems/a99b0379-2887-5bd6-8ee4-598dc07a069a
-- title:
--   A maximal harmonic value propagates along renewal support
-- statement:
--   For a continuous bounded nonnegative harmonic function of a probability law, a point of maximum propagates to every backward translate by a nonnegative integer multiple of a support point.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem maximalRenewalHarmonicValuePropagatesAlongSupportV1
    (A : Measure ℝ) [IsProbabilityMeasure A]
    (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ)
    (hRange : ∀ t, 0 ≤ g t ∧ g t ≤ M)
    (hHarm : ∀ x : ℝ, g x = ∫ y, g (x-y) ∂A)
    (s : ℝ) (hs : s ∈ A.support) (x : ℝ) (hx : g x = M) :
    ∀ n : ℕ, g (x - (n : ℝ)*s) = M := by sorry
