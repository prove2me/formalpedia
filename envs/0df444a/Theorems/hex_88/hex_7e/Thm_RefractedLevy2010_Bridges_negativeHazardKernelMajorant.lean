-- Prove2me | Theorems.hex_88.hex_7e.Thm_RefractedLevy2010_Bridges_negativeHazardKernelMajorant
-- name    : RefractedLevy2010.Bridges.negativeHazardKernelMajorant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:40:46.728854+00:00
-- url     : https://prove2.me/theorems/887e7d5a-3ac3-570a-8e68-e01617d44b61
-- title:
--   A compactly uniform integrable majorant for the renormalized negative jump hazard
-- statement:
--   A compactly uniform integrable majorant for the renormalized negative jump hazard.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativeHazardKernelMajorant (W : ℝ → ℝ) (hWn : ∀ z,0≤W z) (hWmon : Monotone W)
    (hW0 : ∀ z<0,W z=0)
    (a b r : ℝ) (ha : 0<a) (hab : a≤b) (hr : 0<r) (K : ℝ≥0)
    (hLip : LipschitzOnWith K W (Icc (a/2) b)) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈Icc a b,∀ y>0,
      |Real.exp (-r*y)*W x-W (x-y)| ≤ C*(Real.exp (-r*y)-Real.exp (-(r+1)*y))  := by sorry
