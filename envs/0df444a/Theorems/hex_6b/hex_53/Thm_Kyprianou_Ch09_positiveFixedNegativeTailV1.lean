-- Prove2me | Theorems.hex_6b.hex_53.Thm_Kyprianou_Ch09_positiveFixedNegativeTailV1
-- name    : Kyprianou.Ch09.positiveFixedNegativeTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:48:58.28969+00:00
-- url     : https://prove2.me/theorems/6b532a40-fb79-539a-a761-cfda3de254f3
-- title:
--   Strictly negative observations contain a fixed negative tail of positive measure
-- statement:
--   If a real observation is not almost surely nonnegative, it lies strictly below some fixed negative threshold with positive measure.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Archimedean.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch09.positiveFixedNegativeTailV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (h : ¬ ∀ᵐ ω ∂P, 0 ≤ Z ω) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < P {ω | Z ω < -ε} := by sorry
