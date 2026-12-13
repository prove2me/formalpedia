-- Prove2me | Theorems.hex_6b.hex_dc.Thm_RefractedLevy2010_Bridges_creepingPositiveThresholdFromScale
-- name    : RefractedLevy2010.Bridges.creepingPositiveThresholdFromScale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:08:45.050853+00:00
-- url     : https://prove2.me/theorems/6bdc344a-4c32-504a-a381-10d32b552a49
-- title:
--   Exact positive-reserve creeping formula at a positive refraction threshold
-- statement:
--   Exact positive-reserve creeping formula at a positive refraction threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.creepingPositiveThresholdFromScale {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ b x q r : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hb : 0<b) (hx : 0<x) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V) (hr : IsRoot (fun θ=>X.ψ θ-δ*θ) q r)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ b r x y) :
    z W V q δ b x - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b x 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ b r x y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal =
      if X.σ=0 then 0 else X.σ^2/2*(rightDeriv W x+δ*(∫ z in b..x,V (x-z)*iteratedDeriv 2 W z)-
        tailLaplace (iteratedDeriv 2 W) r b/tailLaplace (deriv W) r b*w W V δ b x 0)  := by sorry
