-- Prove2me | Theorems.hex_96.hex_2a.Thm_RefractedLevy2010_Bridges_correctedScaleDerivativeAC
-- name    : RefractedLevy2010.Bridges.correctedScaleDerivativeAC
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:07:43.535546+00:00
-- url     : https://prove2.me/theorems/962a32dc-9b10-5ad9-baa1-151fc855fad6
-- title:
--   Corrected scale derivative is absolutely continuous at the Gaussian origin
-- statement:
--   Corrected scale derivative is absolutely continuous at the Gaussian origin.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.correctedScaleDerivativeAC (W : ℝ → ℝ) (g r : ℝ)
    (hC : ContDiffOn ℝ 1 (deriv W) (Ioi 0))
    (hc : ContinuousOn (fun z : ℝ=>if z=0 then g else deriv W z) (Ici 0))
    (hI : IntegrableOn (fun z=>Real.exp (-r*z)*deriv W z) (Ioi 0))
    (hJ : IntegrableOn (fun z=>Real.exp (-r*z)*deriv (deriv W) z) (Ioi 0)) :
    (∀ t≥0, AbsolutelyContinuousOnInterval (fun z : ℝ=>if z=0 then g else deriv W z) 0 t) ∧
    (∫ z in Ioi (0:ℝ),Real.exp (-r*z)*deriv (deriv W) z) =
      r*(∫ z in Ioi (0:ℝ),Real.exp (-r*z)*deriv W z)-g  := by sorry
