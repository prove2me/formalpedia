-- Prove2me | Theorems.hex_9e.hex_7e.Thm_RefractedLevy2010_Bridges_gaussianScaleSecondDerivativeWeightedTail
-- name    : RefractedLevy2010.Bridges.gaussianScaleSecondDerivativeWeightedTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:55.780997+00:00
-- url     : https://prove2.me/theorems/9e7e6081-0a17-5a89-bdb9-7664bebb0977
-- title:
--   Integrability of a Gaussian scale second derivative at an actual positive Laplace rate
-- statement:
--   Integrability of a Gaussian scale second derivative at an actual positive Laplace rate.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000

theorem RefractedLevy2010.Bridges.gaussianScaleSecondDerivativeWeightedTail {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (W : ℝ → ℝ) (hW : Monotone W) (hn : ∀ x,0≤W x)
    (hC : ContDiffOn ℝ 2 W (Ioi 0))
    (hσ : 0<X.σ) (q b r : ℝ) (hq : 0≤q) (hb : 0<b) (hr : 0≤r)
    (hGen : ∀ x>0,X.generator W x-q*W x=0)
    (hI₀ : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi b))
    (hI₁ : IntegrableOn (fun z=>Real.exp (-r*z)*deriv W z) (Ioi b)) :
    IntegrableOn (fun z=>Real.exp (-r*z)*iteratedDeriv 2 W z) (Ioi b)  := by sorry
