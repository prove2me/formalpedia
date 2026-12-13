-- Prove2me | Theorems.hex_bc.hex_da.Thm_RefractedLevy2010_Bridges_farUpperConvolutionRatio
-- name    : RefractedLevy2010.Bridges.farUpperConvolutionRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:07:30.619875+00:00
-- url     : https://prove2.me/theorems/bcdacbcc-d69e-5336-a3bf-ba5a36d7d22c
-- title:
--   Normalized scale convolution converges to the weighted infinite tail
-- statement:
--   Use the sectorwise scale-ratio bound, vanishing outside the origin, and dominated convergence against the weighted tail.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.farUpperConvolutionRatio (V g : ℝ → ℝ) (r b : ℝ) (hb : 0 ≤ b)
    (hVm : Measurable V) (hgm : Measurable g) (hV0 : ∀ x < 0, V x = 0)
    (hVn : ∀ x, 0 ≤ V x) (hVpos : ∀ x > 0, 0 < V x)
    (hgn : ∀ x ≥ b, 0 ≤ g x)
    (hT : ∀ z : ℝ, Tendsto (fun a : ℝ => V (a-z)/V a) atTop (𝓝 (Real.exp (-r*z))))
    (hB : ∀ a z : ℝ, 0 ≤ z → 0 < V a → V (a-z)/V a ≤ Real.exp (-r*z))
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*g z) (Ioi b)) :
    Tendsto (fun a : ℝ => (∫ z in b..a,V (a-z)*g z)/V a) atTop
      (𝓝 (∫ z in Ioi b, Real.exp (-r*z)*g z))  := by sorry
