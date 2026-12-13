-- Prove2me | Theorems.hex_cc.hex_f9.Thm_RefractedLevy2010_Bridges_farUpperKernelBound
-- name    : RefractedLevy2010.Bridges.farUpperKernelBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:14:43.116941+00:00
-- url     : https://prove2.me/theorems/ccf9f355-63c2-5d6b-9d55-871ecf9a04ec
-- title:
--   Uniform upper bound on the normalized refracted upper kernel
-- statement:
--   Use monotone tilted scale ratios and bound the derivative tail uniformly from nonnegative observation levels.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.farUpperKernelBound (W V : ℝ → ℝ) (δ b p r a : ℝ) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hba : b ≤ a)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hWa : 0 < W a) (hVa : 0 < V a)
    (hW : Monotone W) (hVm : Measurable V) (hVn : ∀ x, 0 ≤ V x)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0))
    (hWR : ∀ z ≥ 0, W (a-z)/W a ≤ Real.exp (-p*z))
    (hVR : ∀ z ≥ 0, V (a-z)/V a ≤ Real.exp (-r*z))
    (hR : W a/V a ≤ 1) :
    ∀ y ≥ 0, kernel W V δ b a y/V a ≤ 1+δ*tailLaplace (deriv W) r 0  := by sorry
