-- Prove2me | Theorems.hex_55.hex_77.Thm_RefractedLevy2010_Bridges_negativeTailScaleKernelLaplaceWithProduct
-- name    : RefractedLevy2010.Bridges.negativeTailScaleKernelLaplaceWithProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:41:58.476672+00:00
-- url     : https://prove2.me/theorems/557782dc-57d9-5491-bb06-5ef325c5c3a8
-- title:
--   The absolute double integrability of the renormalized classical Lévy jump hazard
-- statement:
--   The absolute double integrability of the renormalized classical Lévy jump hazard.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativeTailScaleKernelLaplaceWithProduct (W A : ℝ → ℝ) (hWm : Measurable W) (hAm : Measurable A)
    (hWn : ∀ z,0≤W z) (hAn : ∀ z,0≤A z) (hW0 : ∀ z<0,W z=0) (hWmon : Monotone W)
    (r θ : ℝ) (hr : 0<r) (hθ : 0<θ)
    (hL : IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0))
    (hA₁ : IntegrableOn (fun y => (Real.exp (-r*y)-Real.exp (-(r+θ)*y))*A y) (Ioi 0))
    (hA₂ : IntegrableOn (fun y => (Real.exp (-θ*y)-Real.exp (-(r+θ)*y))*A y) (Ioi 0)) :
    let H (x : ℝ) := ∫ y in Ioi (0:ℝ),(Real.exp (-r*y)*W x-W (x-y))*A y
    Integrable (fun p : ℝ × ℝ => Real.exp (-θ*p.1)*(Real.exp (-r*p.2)*W p.1-W (p.1-p.2))*A p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) ∧
    IntegrableOn (fun x => Real.exp (-θ*x)*H x) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ),Real.exp (-θ*x)*H x)
      = tailLaplace W θ 0*(∫ y in Ioi (0:ℝ),(Real.exp (-r*y)-Real.exp (-θ*y))*A y)  := by sorry
