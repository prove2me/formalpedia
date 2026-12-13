-- Prove2me | Theorems.hex_c1.hex_c0.Thm_RefractedLevy2010_Bridges_fullDensityFromTranslationLimit
-- name    : RefractedLevy2010.Bridges.fullDensityFromTranslationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:17.017214+00:00
-- url     : https://prove2.me/theorems/c1c06b67-21bc-5981-933c-7b867491e544
-- title:
--   Exact assembly of the full density from the normalized limit
-- statement:
--   Combine the exponential factors and the limiting derivative tail denominator.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
noncomputable section

theorem RefractedLevy2010.Bridges.fullDensityFromTranslationLimit (W V : ℝ → ℝ) (δ b p r x y : ℝ) (hp : 0 < p) (hpr : p < r) :
    (h V δ b p x / (p*Real.exp ((p-r)*b)/(r-p))) *
      (if b ≤ y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b) -
      kernel W V δ b x y = fullDensity W V δ b p r x y  := by sorry
