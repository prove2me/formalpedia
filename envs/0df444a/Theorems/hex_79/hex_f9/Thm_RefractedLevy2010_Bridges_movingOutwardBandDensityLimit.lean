-- Prove2me | Theorems.hex_79.hex_f9.Thm_RefractedLevy2010_Bridges_movingOutwardBandDensityLimit
-- name    : RefractedLevy2010.Bridges.movingOutwardBandDensityLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:46.437639+00:00
-- url     : https://prove2.me/theorems/79f9dc88-4da3-58d4-9fdf-18a715c9b5f3
-- title:
--   Exact convergence and boundedness of the moving outward band density
-- statement:
--   Exact convergence and boundedness of the moving outward band density.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.movingOutwardBandDensityLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0≤q) (hUBV : ¬ X.BoundedVariation)
    (ha : 0<a) (hb : 0≤b) (hba : b≤a) (hx : 0≤x) (hxa : x≤a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (hWc : Continuous W) (hVc : Continuous V) (hWm : Monotone W) (hVm : Monotone V)
    (hWn : ∀ t,0≤W t) (hVn : ∀ t,0≤V t)
    (hD : ∀ L ≥ (0:ℝ),IntegrableOn (deriv W) (Ioc 0 L))
    (hWa : 0<W a)
    (e : ℕ → ℝ) (he : ∀ n,0<e n) (heL : Tendsto e atTop (𝓝 0)) :
    let fn (n : ℕ) (y : ℝ) := bandDensity W V δ (b+e n) (a+2*e n) (x+e n) (y+e n)
    (∀ y,Tendsto (fun n => fn n y) atTop (𝓝 (bandDensity W V δ b a x y))) ∧
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ y,fn n y≤C  := by sorry
