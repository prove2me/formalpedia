-- Prove2me | Theorems.hex_71.hex_95.Thm_KLP2012_Bridges_delayedCashTranslate
-- name    : KLP2012.Bridges.delayedCashTranslate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:41.242611+00:00
-- url     : https://prove2.me/theorems/7195088c-658e-5c36-af7a-24d2d3d3d986
-- title:
--   Translation of discounted post-delay payouts
-- statement:
--   Translate Lebesgue time by s; the discount factors and the singleton endpoint is null.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.delayedCashTranslate (s : ℝ≥0) (q δ : ℝ) (κ : ℝ≥0∞) :
    (∫ t in {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t < (s:ℝ≥0∞)+κ},
        Real.exp (-q*t)*δ) =
      Real.exp (-q*(s:ℝ))*(∫ t in {t : ℝ | 0≤t ∧ ENNReal.ofReal t<κ},Real.exp (-q*t)*δ)  := by sorry
