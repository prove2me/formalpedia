-- Prove2me | Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
-- name    : RefractedLevy2010.Bridges.rootTiltScalesAndTails
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:23:18.604139+00:00
-- url     : https://prove2.me/theorems/aa1066cc-c43c-50d1-b909-8702b569718b
-- title:
--   Analytic control of the two root-tilted scales and their derivative tails
-- statement:
--   Both positive roots give monotone convergent tilts; the larger root gives an integrable and strictly positive original scale derivative tail.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.rootTiltScalesAndTails {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r) :
    0 < p ∧ p < r ∧
    Monotone (fun x => Real.exp (-p*x)*W x) ∧
    Monotone (fun x => Real.exp (-r*x)*V x) ∧
    IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0) ∧
    0 < tailLaplace (deriv W) r b ∧
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 C) ∧
      Tendsto (fun x : ℝ => Real.exp (-r*x)*V x) atTop (𝓝 D)  := by sorry
