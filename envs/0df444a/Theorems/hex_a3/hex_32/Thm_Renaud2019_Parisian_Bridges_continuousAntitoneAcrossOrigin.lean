-- Prove2me | Theorems.hex_a3.hex_32.Thm_Renaud2019_Parisian_Bridges_continuousAntitoneAcrossOrigin
-- name    : Renaud2019.Parisian.Bridges.continuousAntitoneAcrossOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:48:46.079674+00:00
-- url     : https://prove2.me/theorems/a332bc2d-7031-5340-8150-895756921ee9
-- title:
--   Continuous antitone across origin
-- statement:
--   The continuous antitone across origin step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

open Set
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.continuousAntitoneAcrossOrigin (l u : ℝ) (hl : l ≤ 0) (hu : 0 ≤ u)
    (F : ℝ → ℝ) (hFc : ContinuousOn F (Icc l u))
    (hD : ∀ s ∈ Ioo l u, s ≠ 0 → ∃ d ≤ 0, HasDerivAt F d s) :
    AntitoneOn F (Icc l u) := by sorry
