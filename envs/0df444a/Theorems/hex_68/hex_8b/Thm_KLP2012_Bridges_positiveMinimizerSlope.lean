-- Prove2me | Theorems.hex_68.hex_8b.Thm_KLP2012_Bridges_positiveMinimizerSlope
-- name    : KLP2012.Bridges.positiveMinimizerSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:24:29.887511+00:00
-- url     : https://prove2.me/theorems/688b30fc-e446-50d5-ada5-ee2a0cf04142
-- title:
--   A constrained convex minimizer is positive exactly when the interior derivative is negative somewhere
-- statement:
--   A constrained convex minimizer is positive exactly when the interior derivative is negative somewhere.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.positiveMinimizerSlope (H : ℝ → ℝ) (b : ℝ) (hb : 0≤b)
    (hC : ContinuousOn H (Ici 0)) (hV : ConvexOn ℝ (Ici 0) H)
    (hD : ∀ x>0,DifferentiableAt ℝ H x)
    (hM : ∀ x≥0,H b≤H x)
    (hU : ∀ x≥0, x≠b → H b<H x) :
    (0<b ↔ ∃ x>0, deriv H x<0) ∧
    ∀ x>0,∀ y>0,x≤y → deriv H x≤deriv H y  := by sorry
