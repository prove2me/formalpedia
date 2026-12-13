-- Prove2me | Theorems.hex_d0.hex_fd.Thm_RefractedLevy2010_Bridges_gaussianScaleDerivativeConvolution
-- name    : RefractedLevy2010.Bridges.gaussianScaleDerivativeConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:07:43.577741+00:00
-- url     : https://prove2.me/theorems/d0fd40d4-f64a-5fcf-b661-0e47ed9fc6e3
-- title:
--   Exact derivative convolution for Gaussian drift-shifted scales
-- statement:
--   Exact derivative convolution for Gaussian drift-shifted scales.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.gaussianScaleDerivativeConvolution (W V : ℝ → ℝ) (δ g B : ℝ) (hB : 0≤B)
    (hV0 : ∀ z<0,V z=0) (hVc : ContinuousOn V (Ici 0)) (hVmon : Monotone V) (hVn : ∀ z,0≤V z)
    (hWc : ContinuousOn (deriv W) (Ioi 0)) (hDv : ContinuousOn (deriv V) (Ioi 0))
    (hJ : ∀ t≥0,IntegrableOn (deriv (deriv W)) (Ioc 0 t))
    (hT : ∀ θ>B,
      IntegrableOn (fun z=>Real.exp (-θ*z)*deriv W z) (Ioi 0) ∧
      IntegrableOn (fun z=>Real.exp (-θ*z)*deriv V z) (Ioi 0) ∧
      IntegrableOn (fun z=>Real.exp (-θ*z)*V z) (Ioi 0) ∧
      IntegrableOn (fun z=>Real.exp (-θ*z)*deriv (deriv W) z) (Ioi 0) ∧
      tailLaplace (deriv (deriv W)) θ 0 = θ*tailLaplace (deriv W) θ 0-g ∧
      tailLaplace (deriv V) θ 0-tailLaplace (deriv W) θ 0 =
        δ*tailLaplace V θ 0*(θ*tailLaplace (deriv W) θ 0)) :
    ∀ x>0, deriv V x = deriv W x+δ*(g*V x+∫ z in (0:ℝ)..x,V (x-z)*deriv (deriv W) z)  := by sorry
