-- Prove2me | Theorems.hex_4a.hex_01.Thm_shortKilledJumpCountRateIdentifiesIntensityV1
-- name    : shortKilledJumpCountRateIdentifiesIntensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:17:01.898794+00:00
-- url     : https://prove2.me/theorems/4a01da46-759a-5342-9181-3cedf5d23c80
-- title:
--   Averaged short killed jump counts recover the jump intensity
-- statement:
--   If the expected count on the first h local-time labels equals a fixed jump intensity multiplied by the exponential survival integral over those labels, its value divided by h tends to the original intensity, including infinite intensity.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem shortKilledJumpCountRateIdentifiesIntensityV1
    (eta : ℝ) (he : 0 ≤ eta) (intensity : ENNReal) (expectedCount : ℝ → ENNReal)
    (hCounts : ∀ h : ℝ, 0 < h →
      expectedCount h = (∫⁻ r in Ioc 0 h,
        ENNReal.ofReal (Real.exp (-eta*r)) ∂volume) * intensity) :
    Tendsto (fun h : ℝ => ENNReal.ofReal (1/h) * expectedCount h)
      (nhdsWithin 0 (Ioi 0)) (𝓝 intensity) := by sorry
