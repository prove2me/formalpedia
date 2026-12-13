-- Prove2me | Theorems.hex_53.hex_b1.Thm_RefractedLevy2010_Bridges_reflectedAbsolutelyContinuous
-- name    : RefractedLevy2010.Bridges.reflectedAbsolutelyContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:35:02.360142+00:00
-- url     : https://prove2.me/theorems/53b16e51-f0c7-591f-8710-42899718ea68
-- title:
--   Absolute continuity is preserved by reflection of the input
-- statement:
--   Reflect the interval derivative integral and use it as a primitive on the new interval.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem RefractedLevy2010.Bridges.reflectedAbsolutelyContinuous (F : ℝ → ℝ) (a b x : ℝ) (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F (x-b) (x-a)) :
    AbsolutelyContinuousOnInterval (fun s => F (x-s)) a b  := by sorry
