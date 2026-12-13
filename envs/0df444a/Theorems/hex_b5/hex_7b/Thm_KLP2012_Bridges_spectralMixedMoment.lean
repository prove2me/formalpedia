-- Prove2me | Theorems.hex_b5.hex_7b.Thm_KLP2012_Bridges_spectralMixedMoment
-- name    : KLP2012.Bridges.spectralMixedMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:13:11.135505+00:00
-- url     : https://prove2.me/theorems/b57bb933-057f-58e3-affa-8f88c799332c
-- title:
--   Fubini identity for a damped spectral moment
-- statement:
--   At a reserve strictly above the finite integration cutoff, the product of the absolute driver and the exponentially damped spectral moment is integrable. Swap the integrals.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.spectralMixedMoment (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ)
    (hw : Measurable w) (b : ℝ) (hI : IntegrableOn w (Ioo (0:ℝ) b))
    (n : ℕ) (x : ℝ) (hx : b<x) :
    let J (t : ℝ) := ∫ y in Ioo (0:ℝ) b, Real.exp (y*t)*w y
    IntegrableOn (fun t=>t^n*Real.exp (-x*t)*J t) (Ioi (0:ℝ)) μ ∧
    (∫ y in Ioo (0:ℝ) b,w y*(∫ t in Ioi (0:ℝ), t^n*Real.exp (-(x-y)*t) ∂μ)) =
      ∫ t in Ioi (0:ℝ),t^n*Real.exp (-x*t)*J t ∂μ  := by sorry
