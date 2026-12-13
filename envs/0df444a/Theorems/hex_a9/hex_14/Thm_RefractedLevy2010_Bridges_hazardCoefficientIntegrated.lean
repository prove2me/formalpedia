-- Prove2me | Theorems.hex_a9.hex_14.Thm_RefractedLevy2010_Bridges_hazardCoefficientIntegrated
-- name    : RefractedLevy2010.Bridges.hazardCoefficientIntegrated
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:26.90743+00:00
-- url     : https://prove2.me/theorems/a91496c3-967c-5577-a795-090ad052deda
-- title:
--   Integrate the normalized refracted hazard tail coefficient by Fubini
-- statement:
--   Integrate the normalized refracted hazard tail coefficient by Fubini.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.hazardCoefficientIntegrated (W A : ℝ → ℝ) (δ b r : ℝ)
    (hTail : ∀ y>0,y≠b →
      Real.exp (-r*y)*tailLaplace (deriv W) r b-
        (if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b) =
      r*(∫ z in Ioi b,Real.exp (-r*z)*(Real.exp (-r*y)*W z-W (z-y)))-
        Real.exp (-r*b)*(Real.exp (-r*y)*W b-W (b-y))) :
    let f (z y : ℝ) := Real.exp (-r*y)*W z-W (z-y)
    let H (z : ℝ) := ∫ y in Ioi (0:ℝ), f z y*A y
    let c (y : ℝ) := if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b
    let T (y : ℝ) := (Real.exp (-r*y)*tailLaplace (deriv W) r b-c y)*A y
    IntegrableOn (fun y=>f b y*A y) (Ioi 0) →
    Integrable (fun p : ℝ × ℝ => Real.exp (-r*p.1)*f p.1 p.2*A p.2)
        ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) →
    IntegrableOn T (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),T y) =
        r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b  := by sorry
