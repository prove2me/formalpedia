-- Prove2me | Theorems.hex_99.hex_f4.Thm_RefractedLevy2010_Bridges_refractedKernelTranslation
-- name    : RefractedLevy2010.Bridges.refractedKernelTranslation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:16.58083+00:00
-- url     : https://prove2.me/theorems/99f492b9-4cf1-5434-acd8-4fad1d84e894
-- title:
--   Spatial translation leaves refracted kernels unchanged
-- statement:
--   Translate the paths and the convolution variable by the same shift.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory RefractedLevy2010

theorem RefractedLevy2010.Bridges.refractedKernelTranslation (W V : ℝ → ℝ) (δ b x y c : ℝ) :
    w W V δ (b+c) (x+c) (y+c) = w W V δ b x y ∧
      kernel W V δ (b+c) (x+c) (y+c) = kernel W V δ b x y  := by sorry
