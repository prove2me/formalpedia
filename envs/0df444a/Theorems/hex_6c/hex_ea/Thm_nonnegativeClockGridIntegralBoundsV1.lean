-- Prove2me | Theorems.hex_6c.hex_ea.Thm_nonnegativeClockGridIntegralBoundsV1
-- name    : nonnegativeClockGridIntegralBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:45:08.706726+00:00
-- url     : https://prove2.me/theorems/6cea609b-9cd1-52f8-8068-5f013610cec4
-- title:
--   Exponential grid bounds for a monotone occupation integrand
-- statement:
--   A clock with geometric masses on adjacent intervals bounds the integral of a nondecreasing nonnegative test between the lower endpoint and upper endpoint geometric sums.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.16; exponential-clock geometric grid

import Mathlib
open MeasureTheory Filter Set Function
open scoped ENNReal
set_option autoImplicit false

theorem nonnegativeClockGridIntegralBoundsV1
    (eta : Measure Real) (d r : Real) (hd : 0 < d) (hr : 0 ≤ r) (hr1 : r < 1)
    (hClock : ∀ n : Nat, eta (Ico (d*(n:Real)) (d*((n:Real)+1))) =
        ENNReal.ofReal ((1-r)*r^n))
    (B : Real → ENNReal) (hB : ∀ t : Real, B t ≤ 1)
    (hMon : ∀ s t : Real, 0 ≤ s → s ≤ t → B s ≤ B t) :
    (1-r) * (∑' n : Nat, r^n * (B (d*(n:Real))).toReal) ≤
      (∫⁻ t in Ici (0:Real), B t ∂eta).toReal ∧
    (∫⁻ t in Ici (0:Real), B t ∂eta).toReal ≤
      (1-r) * (∑' n : Nat, r^n * (B (d*((n:Real)+1))).toReal) := by sorry
