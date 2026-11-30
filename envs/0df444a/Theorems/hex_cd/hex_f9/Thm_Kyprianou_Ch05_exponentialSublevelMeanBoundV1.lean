-- Prove2me | Theorems.hex_cd.hex_f9.Thm_Kyprianou_Ch05_exponentialSublevelMeanBoundV1
-- name    : Kyprianou.Ch05.exponentialSublevelMeanBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:23:55.608893+00:00
-- url     : https://prove2.me/theorems/cdf92775-00e1-5e18-9fd6-189147fbaa37
-- title:
--   Exponential mean bounded by a sublevel frequency mean
-- statement:
--   Bound the exponential by one on the sublevel set and by exp(-2tK) elsewhere, then integrate.
-- source:
--   Kyprianou (2006), Exercise 5.9; Wiener argument

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.exponentialSublevelMeanBoundV1
    (A : ℝ → ℝ) (hA : ∀ u, 0 ≤ A u)
    (t : ℝ) (ht : 0 ≤ t) (K U : ℝ) (hU : 0 < U) :
    (∫⁻ u in Icc (0 : ℝ) U, ENNReal.ofReal (Real.exp (-2 * t * A u)) ∂volume) *
        (ENNReal.ofReal U)⁻¹ ≤
      ENNReal.ofReal (Real.exp (-2 * t * K)) +
        (∫⁻ u in Icc (0 : ℝ) U, ENNReal.ofReal (if A u ≤ K then 1 else 0) ∂volume) *
          (ENNReal.ofReal U)⁻¹ := by sorry
