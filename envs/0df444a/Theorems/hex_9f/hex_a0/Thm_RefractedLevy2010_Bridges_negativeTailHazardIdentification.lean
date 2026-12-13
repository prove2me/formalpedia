-- Prove2me | Theorems.hex_9f.hex_a0.Thm_RefractedLevy2010_Bridges_negativeTailHazardIdentification
-- name    : RefractedLevy2010.Bridges.negativeTailHazardIdentification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:43:52.865368+00:00
-- url     : https://prove2.me/theorems/9fa0bb54-d5d6-58b6-86d5-ed880d380533
-- title:
--   Identify the renormalized classical jump hazard in terms of W, Z, and the Gaussian slope
-- statement:
--   Identify the renormalized classical jump hazard in terms of W, Z, and the Gaussian slope.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.negativeTailHazardIdentification {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬(X.BoundedVariation ∧ X.drift≤0)) (q r B : ℝ) (hq : 0≤q) (hr : 0<r)
    (hRay : ∀ θ>B,q<X.ψ θ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a b))
    (hD : ContinuousOn (fun x => (X.σ^2/2)*deriv W x) (Ioi 0))
    (h0 : (X.σ^2/2)*W 0=0) :
    let H (x : ℝ) := ∫ y in Ioi (0:ℝ),(Real.exp (-r*y)*W x-W (x-y))*(X.ν (Iio (-y))).toReal
    ∀ x>0, H x = Z W q x - (X.ψ r/r-X.σ^2/2*r)*W x-(X.σ^2/2)*deriv W x  := by sorry
