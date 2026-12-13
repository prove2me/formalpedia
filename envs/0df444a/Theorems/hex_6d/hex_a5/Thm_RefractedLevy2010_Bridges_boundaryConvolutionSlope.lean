-- Prove2me | Theorems.hex_6d.hex_a5.Thm_RefractedLevy2010_Bridges_boundaryConvolutionSlope
-- name    : RefractedLevy2010.Bridges.boundaryConvolutionSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:41:47.830276+00:00
-- url     : https://prove2.me/theorems/6da5eb32-064f-59d6-b159-d12c35daed6e
-- title:
--   One-sided slope of the refraction convolution at its starting threshold
-- statement:
--   The convolution vanishes on the left. Its right derivative is the product of the kernel value at zero and the density value at the threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter MeasureTheory
open scoped Topology

theorem RefractedLevy2010.Bridges.boundaryConvolutionSlope (V g : ℝ → ℝ) (b c : ℝ) (hcb : c < b)
    (h0 : ∀ z < 0, V z = 0) (hV : ContinuousOn V (Ici 0))
    (hg : ContinuousOn g (Ici c)) :
    (∀ x ≤ b, (∫ z in b..x, V (x-z)*g z) = 0) ∧
    HasDerivWithinAt (fun x => ∫ z in b..x, V (x-z)*g z)
      (V 0 * g b) (Ici b) b  := by sorry
