-- Prove2me | Theorems.hex_95.hex_78.Thm_RefractedLevy2010_Bridges_farUpperBandDensityAnalysis
-- name    : RefractedLevy2010.Bridges.farUpperBandDensityAnalysis
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:14:43.215014+00:00
-- url     : https://prove2.me/theorems/95788c0f-a4b9-5217-9e39-c4f6934eedeb
-- title:
--   Band densities converge to the lower-killed resolvent formula with a uniform bound
-- statement:
--   Take the normalized kernel limit and divide by the positive derivative tail at the refraction level.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 950000

theorem RefractedLevy2010.Bridges.farUpperBandDensityAnalysis {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r) :
    (∀ y, Tendsto (fun a : ℝ => bandDensity W V δ b a x y) atTop (𝓝 (downDensity W V δ b r x y))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in atTop, ∀ y, bandDensity W V δ b a x y ≤ C  := by sorry
