-- Prove2me | Theorems.hex_aa.hex_c4.Thm_RefractedLevy2010_Bridges_slidingWindowLIntegralBound
-- name    : RefractedLevy2010.Bridges.slidingWindowLIntegralBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:29.401361+00:00
-- url     : https://prove2.me/theorems/aac42c97-41ea-555a-b1c7-e061becc83be
-- title:
--   A weighted nonnegative sliding-window integral has the overlap-length bound
-- statement:
--   A weighted nonnegative sliding-window integral has the overlap-length bound.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.slidingWindowLIntegralBound (g : ℝ → ℝ≥0∞) (hG : Measurable g)
    (b T y : ℝ) (hy : 0≤y) :
    (∫⁻ x in Ioc b T, ∫⁻ z in Ioc (x-y) x, g z) ≤
      ENNReal.ofReal y*(∫⁻ z in Ioc (b-y) T,g z)  := by sorry
