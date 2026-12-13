-- Prove2me | Theorems.hex_71.hex_eb.Thm_RefractedLevy2010_Bridges_refractedJumpHazardBelowThreshold
-- name    : RefractedLevy2010.Bridges.refractedJumpHazardBelowThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:01.94823+00:00
-- url     : https://prove2.me/theorems/71ebcd06-817b-5cbf-a4d3-f356fe550428
-- title:
--   Negative jump hazard transport below the refraction threshold
-- statement:
--   Negative jump hazard transport below the refraction threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.refractedJumpHazardBelowThreshold (W V A : ℝ → ℝ) (δ b r x : ℝ) (hxb : x≤b)
    (hW0 : ∀ z<0,W z=0) (hV0 : ∀ z<0,V z=0)
    (hTail : ∀ y>0,y≠b →
      Real.exp (-r*y)*tailLaplace (deriv W) r b-
        (if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b) =
      r*(∫ z in Ioi b,Real.exp (-r*z)*(Real.exp (-r*y)*W z-W (z-y)))-
        Real.exp (-r*b)*(Real.exp (-r*y)*W b-W (b-y))) :
    let f (z y : ℝ) := Real.exp (-r*y)*W z-W (z-y)
    let H (z : ℝ) := ∫ y in Ioi (0:ℝ), f z y*A y
    tailLaplace (deriv W) r b≠0 →
    IntegrableOn (fun y=>f b y*A y) (Ioi 0) →
    IntegrableOn (fun y=>f x y*A y) (Ioi 0) →
    Integrable (fun p : ℝ × ℝ => Real.exp (-r*p.1)*f p.1 p.2*A p.2)
        ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) →
    IntegrableOn (fun y=>downDensity W V δ b r x y*A y) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),downDensity W V δ b r x y*A y) =
      H x - (w W V δ b x 0)/tailLaplace (deriv W) r b*
        (r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b)  := by sorry
