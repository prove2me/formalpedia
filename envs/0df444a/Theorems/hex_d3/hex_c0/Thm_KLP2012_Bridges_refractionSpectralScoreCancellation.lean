-- Prove2me | Theorems.hex_d3.hex_c0.Thm_KLP2012_Bridges_refractionSpectralScoreCancellation
-- name    : KLP2012.Bridges.refractionSpectralScoreCancellation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:13:44.603667+00:00
-- url     : https://prove2.me/theorems/d3c04c7b-fd0d-5233-a209-9dba1fe14206
-- title:
--   The fitted refraction spectral score has a single crossing
-- statement:
--   Subtract the constant fitted slope from the kernel, and integrate that constant contribution exactly. The remaining normalized score is antitone.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.refractionSpectralScoreCancellation (w : ℝ → ℝ) (hm : Measurable w) (b δ B H : ℝ)
    (hb : 0≤b) (hδ : 0≤δ) (hH : 0<H)
    (hw : IntegrableOn w (Ioo (0:ℝ) b)) (hW : ∀ y ∈ Ioo (0:ℝ) b, H≤w y) :
    let J (t : ℝ) := ∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*w y
    let G (t : ℝ) := δ*Real.exp (b*t)+(B/H)*t-(δ/H)*(t*J t)
    let g (t : ℝ) := δ/t+B/H-(δ/H)*(∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*(w y-H))
    AntitoneOn g (Ioi 0) ∧ ∀ t>0,G t=t*g t  := by sorry
