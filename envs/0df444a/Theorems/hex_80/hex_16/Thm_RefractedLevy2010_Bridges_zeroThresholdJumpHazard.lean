-- Prove2me | Theorems.hex_80.hex_16.Thm_RefractedLevy2010_Bridges_zeroThresholdJumpHazard
-- name    : RefractedLevy2010.Bridges.zeroThresholdJumpHazard
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:55.518458+00:00
-- url     : https://prove2.me/theorems/80167976-8d94-546a-bf64-44e9fac66ade
-- title:
--   Classical jump hazard leaves the Gaussian creeping term for the shifted process
-- statement:
--   Classical jump hazard leaves the Gaussian creeping term for the shifted process.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.zeroThresholdJumpHazard {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (Y : SpectrallyNegativeLevy P 𝓕)
    (hY : ¬(Y.BoundedVariation ∧ Y.drift≤0)) (q r B x : ℝ) (hq : 0≤q) (hr : 0<r)
    (hx : 0<x) (hR : Y.ψ r=q) (hRay : ∀ θ>B,q<Y.ψ θ) (V D : ℝ → ℝ) (hV : IsScaleFunction Y q V)
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K V (Icc a b))
    (hC : ContinuousOn (fun y=>(Y.σ^2/2)*deriv V y) (Ioi 0)) (h0 : (Y.σ^2/2)*V 0=0)
    (hD0 : ∀ y<0,D y=0) (hnD : ∀ᵐ y ∂(volume : Measure ℝ),0≤D y)
    (hD : ∀ y>0,D y=Real.exp (-r*y)*V x-V (x-y)) :
    Z V q x-q/r*V x -
      (∫⁻ y,ENNReal.ofReal (D y)*Y.ν (Iio 0 ∩ {z | y+z<0})).toReal =
      (Y.σ^2/2)*(deriv V x-r*V x)  := by sorry
