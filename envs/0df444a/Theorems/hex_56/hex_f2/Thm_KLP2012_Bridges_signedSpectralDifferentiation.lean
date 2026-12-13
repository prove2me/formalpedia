-- Prove2me | Theorems.hex_56.hex_f2.Thm_KLP2012_Bridges_signedSpectralDifferentiation
-- name    : KLP2012.Bridges.signedSpectralDifferentiation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:13:10.965948+00:00
-- url     : https://prove2.me/theorems/56f237f1-1810-52ef-a910-c6cc8f847076
-- title:
--   Differentiate a signed exponentially damped spectrum
-- statement:
--   Dominate the local difference quotients using a slightly smaller reserve, at which the first weighted spectral moment is integrable.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.signedSpectralDifferentiation (μ : Measure ℝ) (G : ℝ → ℝ) (hm : Measurable G) (b : ℝ)
    (hI : ∀ x>b, IntegrableOn (fun t=>Real.exp (-x*t)*G t) (Ioi (0:ℝ)) μ)
    (hJ : ∀ x>b, IntegrableOn (fun t=>t*(Real.exp (-x*t)*G t)) (Ioi (0:ℝ)) μ)
    (x : ℝ) (hx : b<x) :
    HasDerivAt (fun y=>∫ t in Ioi (0:ℝ),Real.exp (-y*t)*G t ∂μ)
      (-(∫ t in Ioi (0:ℝ),t*(Real.exp (-x*t)*G t) ∂μ)) x  := by sorry
