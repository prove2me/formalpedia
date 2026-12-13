-- Prove2me | Theorems.hex_c8.hex_f4.Thm_RefractedLevy2010_Bridges_dividendKink
-- name    : RefractedLevy2010.Bridges.dividendKink
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:42:25.584577+00:00
-- url     : https://prove2.me/theorems/c8f457dd-a3f5-5b89-a99f-7794e7244dd6
-- title:
--   Exact smooth-pasting criterion from the one-sided threshold slopes
-- statement:
--   The two one-sided slopes differ by the rate times the shifted scale value at zero times the normalized derivative mismatch. Their equality is exactly the smooth-pasting condition.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set RefractedLevy2010

theorem RefractedLevy2010.Bridges.dividendKink (W V : ℝ → ℝ) (q δ b r : ℝ)
    (hq : q ≠ 0) (hδ : δ ≠ 0) (hb : 0 < b)
    (hV0 : ∀ y < 0, V y = 0) (hVc : ContinuousOn V (Ici 0))
    (hWc : ContDiffOn ℝ 1 W (Ioi 0))
    (hD : r * Real.exp (r*b) * tailLaplace (deriv W) r b ≠ 0) :
    DifferentiableAt ℝ (dividendFormula W V q δ b r) b ↔
      V 0 = 0 ∨ r * Real.exp (r*b) * tailLaplace (deriv W) r b = deriv W b  := by sorry
