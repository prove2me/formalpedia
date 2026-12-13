-- Prove2me | Theorems.hex_53.hex_bb.Thm_RefractedLevy2010_Bridges_gaussianZeroThresholdReadback
-- name    : RefractedLevy2010.Bridges.gaussianZeroThresholdReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:08:44.964845+00:00
-- url     : https://prove2.me/theorems/53bbff00-a0e1-554b-8524-331ca9551417
-- title:
--   The Gaussian zero-threshold formula in the original scale functions
-- statement:
--   The Gaussian zero-threshold formula in the original scale functions.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.gaussianZeroThresholdReadback {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ x q r : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hx : 0<x) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V) (hr : IsRoot (fun θ=>X.ψ θ-δ*θ) q r)
    (hσ : 0<X.σ) :
    deriv V x-r*V x = rightDeriv W x+δ*(∫ z in (0:ℝ)..x,V (x-z)*iteratedDeriv 2 W z)-
        tailLaplace (iteratedDeriv 2 W) r 0/tailLaplace (deriv W) r 0*w W V δ 0 x 0  := by sorry
