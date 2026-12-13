-- Prove2me | Theorems.hex_cc.hex_90.Thm_RefractedLevy2010_Bridges_farUpperConvolutionBound
-- name    : RefractedLevy2010.Bridges.farUpperConvolutionBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:59:54.44897+00:00
-- url     : https://prove2.me/theorems/cc909854-9e9a-543c-a883-f3d1775068dc
-- title:
--   Uniform normalized convolution upper bound
-- statement:
--   Control the ratio integrand by an exponential weight and enlarge the nonnegative integration region.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.farUpperConvolutionBound (V g : ℝ → ℝ) (r b a : ℝ) (hba : b ≤ a) (hb : 0 ≤ b)
    (hVm : Measurable V) (hgm : Measurable g)
    (hVn : ∀ x, 0 ≤ V x) (ha : 0 < V a)
    (hgn : ∀ x ≥ b, 0 ≤ g x)
    (hB : ∀ z : ℝ, 0 ≤ z → V (a-z)/V a ≤ Real.exp (-r*z))
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*g z) (Ioi b)) :
    (∫ z in b..a,V (a-z)*g z)/V a ≤ ∫ z in Ioi b,Real.exp (-r*z)*g z  := by sorry
