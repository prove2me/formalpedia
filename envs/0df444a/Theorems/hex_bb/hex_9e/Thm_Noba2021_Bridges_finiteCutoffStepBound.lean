-- Prove2me | Theorems.hex_bb.hex_9e.Thm_Noba2021_Bridges_finiteCutoffStepBound
-- name    : Noba2021.Bridges.finiteCutoffStepBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:33:16.454077+00:00
-- url     : https://prove2.me/theorems/bb9eda5e-8fb5-5e70-8d90-8b775ed3812a
-- title:
--   Uniform transition error for the drift Gaussian and finite-jump cutoff law
-- statement:
--   Match the actual Gaussian and one-jump expansions; the mixed error is bounded by the step length times the mean absolute Gaussian shift.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_14.hex_31.Thm_Noba2021_Bridges_gaussianAffineLipschitzStep
import Theorems.hex_e6.hex_87.Thm_Noba2021_Bridges_finiteJumpTimeLipschitzStep
import Theorems.hex_1b.hex_9b.Thm_Noba2021_Bridges_finiteJumpGaussianStepCombination
import Theorems.hex_c3.hex_94.Thm_Noba2021_Bridges_finiteJumpGeneratorLipschitz
import Theorems.hex_f9.hex_8c.Thm_Noba2021_Bridges_convolutionLipschitzFirstMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteCutoffStepBound (ν J : Measure ℝ) [IsFiniteMeasure ν] [IsProbabilityMeasure J]
    (hν : Integrable (fun z : ℝ => z) ν) (t v : ℝ≥0)
    (hJ : ∀ ξ : ℝ, charFun J ξ =
      Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂ν)))
    (b C E : ℝ) (hC : 0≤C) (hE : 0≤E) (w d e : ℝ → ℝ)
    (L : ℝ≥0) (hw : LipschitzWith L w) (he : ∀ x, |e x|≤E)
    (hT : ∀ x y, |w (x+y)-w x-d x*y-e x/2*y^2|≤C*|y|^3) :
    let G := gaussianReal (b*(t:ℝ)) (t*v)
    let T := (t:ℝ)
    let N := gaussianReal 0 v
    let B (x : ℝ) := ∫ z, w (x+z)-w x ∂ν
    let g (x : ℝ) := b*d x+e x/2*(v:ℝ)+B x
    let R₁ := E/2*(b*T)^2+4*C*(|b*T|^3+(Real.sqrt T)^3*(∫ z, |z|^3 ∂N))
    let R₂ := 2*(L:ℝ)*(ν univ).toReal*(∫ z, |z| ∂ν)*T^2
    let R₃ := T*2*(L:ℝ)*(ν univ).toReal*(|b*T|+(Real.sqrt T)*(∫ z, |z| ∂N))
    Integrable (fun z : ℝ => z) (G∗J) ∧
      ∀ x, |(∫ z, w (x+z) ∂(G∗J))-w x-T*g x|≤R₁+R₂+R₃ := by sorry
