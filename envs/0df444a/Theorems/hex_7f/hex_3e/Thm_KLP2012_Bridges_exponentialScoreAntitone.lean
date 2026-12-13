-- Prove2me | Theorems.hex_7f.hex_3e.Thm_KLP2012_Bridges_exponentialScoreAntitone
-- name    : KLP2012.Bridges.exponentialScoreAntitone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:13:44.066167+00:00
-- url     : https://prove2.me/theorems/7f3eb7c3-26c5-5dd6-8973-739d2e86b46e
-- title:
--   A reciprocal minus a positive exponential moment is decreasing
-- statement:
--   The reciprocal term decreases, and each positive exponential term increases with the spectral variable.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.exponentialScoreAntitone (w : ℝ → ℝ) (b δ A k : ℝ)
    (hw : IntegrableOn w (Ioo (0:ℝ) b)) (hwn : ∀ y ∈ Ioo (0:ℝ) b, 0 ≤ w y)
    (hδ : 0≤δ) (hk : 0≤k) :
    AntitoneOn (fun t=> δ/t+A-k*(∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*w y)) (Ioi 0)  := by sorry
