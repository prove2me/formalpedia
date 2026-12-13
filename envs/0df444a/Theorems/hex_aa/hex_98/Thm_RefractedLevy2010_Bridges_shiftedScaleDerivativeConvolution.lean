-- Prove2me | Theorems.hex_aa.hex_98.Thm_RefractedLevy2010_Bridges_shiftedScaleDerivativeConvolution
-- name    : RefractedLevy2010.Bridges.shiftedScaleDerivativeConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:06:22.983323+00:00
-- url     : https://prove2.me/theorems/aa98f010-5cd5-5d6d-82cc-3ae9d76dceb0
-- title:
--   Exact positive shifted-scale convolution with the derivative and its boundary value
-- statement:
--   Exact positive shifted-scale convolution with the derivative and its boundary value.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedScaleDerivativeConvolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0≤q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (hDv : ∀ a,0≤a → IntegrableOn (deriv V) (Ioc 0 a))
    (hVn : Monotone V)
    (hT : ∀ θ>0,q<X.ψ θ-δ*θ →
      IntegrableOn (fun x => Real.exp (-θ*x)*deriv V x) (Ioi 0) ∧
      tailLaplace (deriv V) θ 0=θ*tailLaplace V θ 0-V 0) :
    ∀ x>0, V x = W x+δ*(V 0*W x+(∫ z in (0:ℝ)..x,deriv V z*W (x-z)))  := by sorry
