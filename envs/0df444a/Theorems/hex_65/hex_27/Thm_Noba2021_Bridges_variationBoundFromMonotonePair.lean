-- Prove2me | Theorems.hex_65.hex_27.Thm_Noba2021_Bridges_variationBoundFromMonotonePair
-- name    : Noba2021.Bridges.variationBoundFromMonotonePair
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:33:54.298462+00:00
-- url     : https://prove2.me/theorems/65276e8e-cb75-5d4a-a8b5-95a8cd8b1576
-- title:
--   Total variation bounded by monotone increments
-- statement:
--   Any expression as a difference of two monotone functions bounds total variation by the sum of their increments.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.variationBoundFromMonotonePair (Y A B : ℝ → ℝ) (s t : ℝ)
    (hA : MonotoneOn A (Icc s t)) (hB : MonotoneOn B (Icc s t))
    (hY : ∀ u ∈ Icc s t, Y u = A u - B u) :
    eVariationOn Y (Icc s t) ≤ ENNReal.ofReal (A t - A s + (B t - B s)) := by sorry
