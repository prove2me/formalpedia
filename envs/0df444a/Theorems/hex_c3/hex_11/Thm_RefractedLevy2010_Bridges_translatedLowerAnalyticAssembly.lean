-- Prove2me | Theorems.hex_c3.hex_11.Thm_RefractedLevy2010_Bridges_translatedLowerAnalyticAssembly
-- name    : RefractedLevy2010.Bridges.translatedLowerAnalyticAssembly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:23:18.656788+00:00
-- url     : https://prove2.me/theorems/c311817c-2eb3-5359-ba82-4d08fab0a3fe
-- title:
--   Exact analytic full-density limit for translated lower barriers
-- statement:
--   Combine the root-tilted scale, numerator and derivative-tail limits without assuming pointwise derivative convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 950000

theorem RefractedLevy2010.Bridges.translatedLowerAnalyticAssembly {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r)
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hpos : ∀ n, 0 < an n)
    (hnb : ∀ n, 0 ≤ an n+b) :
    (∀ y, Tendsto (fun n => downDensity W V δ (b+an n) r (x+an n) (y+an n)) atTop
      (𝓝 (fullDensity W V δ b p r x y))) ∧
    ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u,
      downDensity W V δ (b+an n) r (x+an n) (y+an n) ≤ C  := by sorry
