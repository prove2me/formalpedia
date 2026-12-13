-- Prove2me | Theorems.hex_b8.hex_d4.Thm_RefractedLevy2010_Bridges_refractedJumpHazardAsSpatialOperator
-- name    : RefractedLevy2010.Bridges.refractedJumpHazardAsSpatialOperator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:04:59.33947+00:00
-- url     : https://prove2.me/theorems/b8d4e36f-5d12-598d-94df-dd06aa1be6f5
-- title:
--   Spatial transport of the classical negative jump hazard
-- statement:
--   Spatial transport of the classical negative jump hazard.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal NNReal
noncomputable section

theorem RefractedLevy2010.Bridges.refractedJumpHazardAsSpatialOperator (W V A : ℝ → ℝ) (δ b r x : ℝ) (hb : 0<b) (hbx : b≤x)
    (hAn : ∀ y,0≤A y)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ b r x y)
    (hW0 : ∀ z<0,W z=0) (hV0 : ∀ z<0,V z=0)
    (hWc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval W a d)
    (hVc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval V a d)
    (hConv : ∀ t>0,V t=W t+δ*(V 0*W t+(∫ z in (0:ℝ)..t,deriv V z*W (t-z)))) :
    let f (z y : ℝ) := Real.exp (-r*y)*W z-W (z-y)
    let H (z : ℝ) := ∫ y in Ioi (0:ℝ),f z y*A y
    let c (y : ℝ) := if b≤y then Real.exp (-r*y)/δ
      else tailLaplace (fun s => deriv W (s-y)) r b
    let D := tailLaplace (deriv W) r b
    let w₀ := w W V δ b x 0
    (D≠0) →
    (∀ y>0,y≠b → Real.exp (-r*y)*D-c y =
      r*(∫ z in Ioi b,Real.exp (-r*z)*f z y)-Real.exp (-r*b)*f b y) →
    IntegrableOn (fun y => f b y*A y) (Ioi 0) →
    IntegrableOn (fun y => f x y*A y) (Ioi 0) →
    Integrable (fun p : ℝ × ℝ => Real.exp (-r*p.1)*f p.1 p.2*A p.2)
        ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) →
    Integrable (fun p : ℝ × ℝ => deriv V (x-p.1)*f p.1 p.2*A p.2)
        ((volume.restrict (Ioc b x)).prod (volume.restrict (Ioi (0:ℝ)))) →
    IntegrableOn (fun y=>downDensity W V δ b r x y*A y) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),downDensity W V δ b r x y*A y)
      = H x+δ*(V 0*H x-V (x-b)*H b+(∫ z in b..x,deriv V (x-z)*H z)) -
        w₀/D*(r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b)  := by sorry
