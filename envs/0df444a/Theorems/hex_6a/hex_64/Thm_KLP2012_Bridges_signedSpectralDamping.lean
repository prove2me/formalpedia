-- Prove2me | Theorems.hex_6a.hex_64.Thm_KLP2012_Bridges_signedSpectralDamping
-- name    : KLP2012.Bridges.signedSpectralDamping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:54:24.741888+00:00
-- url     : https://prove2.me/theorems/6a648c5e-9d41-5097-891e-1dc0f8079971
-- title:
--   A single-crossing signed spectral integral stays nonnegative under damping
-- statement:
--   Compare the decreasing exponential factor at the sign-change point of the antitone score, treating the constant-sign cases separately.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib

open MeasureTheory Set
noncomputable section

theorem KLP2012.Bridges.signedSpectralDamping (μ : Measure ℝ) (g w : ℝ → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hw : ∀ t ∈ Ioi (0:ℝ), 0 ≤ w t)
    (hg : AntitoneOn g (Ioi (0:ℝ)))
    (hi : IntegrableOn (fun t => w t * g t) (Ioi (0:ℝ)) μ)
    (hj : IntegrableOn (fun t => Real.exp (-s*t) * (w t * g t)) (Ioi (0:ℝ)) μ)
    (hI : 0 ≤ ∫ t in Ioi (0:ℝ), w t * g t ∂μ) :
    0 ≤ ∫ t in Ioi (0:ℝ), Real.exp (-s*t) * (w t * g t) ∂μ  := by sorry
