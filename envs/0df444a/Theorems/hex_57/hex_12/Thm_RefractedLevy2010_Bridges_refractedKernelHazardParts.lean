-- Prove2me | Theorems.hex_57.hex_12.Thm_RefractedLevy2010_Bridges_refractedKernelHazardParts
-- name    : RefractedLevy2010.Bridges.refractedKernelHazardParts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:04:59.187199+00:00
-- url     : https://prove2.me/theorems/5712c7bf-4d62-53cb-876e-71d7d48cf8af
-- title:
--   Exact spatial integration by parts for the refracted scale kernel
-- statement:
--   Exact spatial integration by parts for the refracted scale kernel.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.refractedKernelHazardParts (W V : ℝ → ℝ) (δ b x y : ℝ) (hb : b≤x) (hy : y≠b) (hxy : y≠x)
    (hW0 : ∀ z<0,W z=0) (hV0 : ∀ z<0,V z=0)
    (hWc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval W a d)
    (hVc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval V a d)
    (hConv : ∀ t>0,V t=W t+δ*(V 0*W t+(∫ z in (0:ℝ)..t,deriv V z*W (t-z)))) :
    kernel W V δ b x y =
      W (x-y)+δ*(V 0*W (x-y)-V (x-b)*W (b-y)+
        (∫ z in b..x,deriv V (x-z)*W (z-y)))  := by sorry
