-- Prove2me | Theorems.hex_a7.hex_4e.Thm_RefractedLevy2010_Bridges_shiftedKernelLaplaceAssembly
-- name    : RefractedLevy2010.Bridges.shiftedKernelLaplaceAssembly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:07:00.892753+00:00
-- url     : https://prove2.me/theorems/a74e7d65-5983-5773-8fa0-95920f16ae6d
-- title:
--   Shifted kernel and derivative convolution assembly
-- statement:
--   Match the common-tail Laplace transforms using the changed drift denominator and the primitive derivative transform. Extend pointwise equality to the origin by continuity.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedKernelLaplaceAssembly (J V F D A : ℝ → ℝ) (d δ C β : ℝ)
    (hcontJ : ContinuousOn (fun x => ∫ s in Ioc (0 : ℝ) x, J s * V (x-s)) (Ici 0))
    (hcontD : ContinuousOn (fun x => ∫ s in Ioc (0 : ℝ) x, D s * V (x-s)) (Ici 0))
    (hcontV : ContinuousOn V (Ici 0)) (hcontF : ContinuousOn F (Ici 0))
    (hL : ∀ θ : ℝ, β < θ →
      let E : ℝ → ℝ := fun z => Real.exp (-(θ*z))
      let L : (ℝ → ℝ) → ℝ := fun G => ∫ s in Ioi (0 : ℝ), E s * G s
      (∀ G ∈ ({J,V,F,D} : Set (ℝ → ℝ)), IntegrableOn (fun s => E s*G s) (Ioi 0)) ∧
      A θ - δ*θ ≠ 0 ∧ L V = (A θ - δ*θ)⁻¹ ∧
      L J = d*C-A θ*L F ∧ L D = θ*L F-C)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ s in Ioc (0 : ℝ) x, J s * V (x-s)) =
      (d-δ)*C*V x - F x - δ*(∫ s in Ioc (0 : ℝ) x, D s * V (x-s))  := by sorry
