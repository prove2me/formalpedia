-- Prove2me | Theorems.hex_71.hex_92.Thm_KLP2012_Bridges_derivativeFromSubquadraticExponent
-- name    : KLP2012.Bridges.derivativeFromSubquadraticExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:43:59.474575+00:00
-- url     : https://prove2.me/theorems/7192d87c-93ea-5e2a-9f16-fe2a469a279d
-- title:
--   A zero-origin log-concave scale with a subquadratic Laplace exponent has infinite right derivative
-- statement:
--   A zero-origin log-concave scale with a subquadratic Laplace exponent has infinite right derivative.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.derivativeFromSubquadraticExponent (W ψ : ℝ → ℝ) (q : ℝ) (hW : ∀ x>0,0<W x)
    (hM : MonotoneOn W (Ioi 0))
    (hc : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0))
    (hC : ConcaveOn ℝ (Ioi 0) (fun x=>Real.log (W x)))
    (hd : ∀ x>0,DifferentiableAt ℝ W x)
    (hLap : ∀ θ>0,q<ψ θ →
       IntegrableOn (fun y=>Real.exp (-θ*y)*W y) (Ioi 0) ∧
       (∫ y in Ioi (0:ℝ),Real.exp (-θ*y)*W y)=(ψ θ-q)⁻¹)
    (hPos : ∀ᶠ θ in atTop,q<ψ θ)
    (hQuad : Tendsto (fun θ=>(ψ θ-q)/θ^2) atTop (𝓝 0)) :
    Tendsto (deriv W) (𝓝[>] (0:ℝ)) atTop  := by sorry
