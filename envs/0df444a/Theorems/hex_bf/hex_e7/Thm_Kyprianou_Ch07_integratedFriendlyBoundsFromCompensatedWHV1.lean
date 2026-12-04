-- Prove2me | Theorems.hex_bf.hex_e7.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromCompensatedWHV1
-- name    : Kyprianou.Ch07.integratedFriendlyBoundsFromCompensatedWHV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-04T17:37:39.237222+00:00
-- url     : https://prove2.me/theorems/bfe75720-c765-56e2-872a-a99e600fdb25
-- title:
--   Integrated friendly bounds from the compensated Wiener–Hopf product
-- statement:
--   For a pure-jump measure supported in the unit band and two finite-first-moment positive ladder tails, the fully compensated Wiener–Hopf product with zero ascending drift implies the two integrated friendly bounds at every positive level.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.integratedFriendlyBoundsFromCompensatedWHV1 (Pi ν μ : Measure ℝ) (e : NNReal)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0)
    (hZero : Pi {0} = 0)
    (hSq : (∫⁻ z, ENNReal.ofReal (z^2) ∂Pi) < ⊤)
    (hνm : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂ν) < ⊤)
    (hμm : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂μ) < ⊤)
    (hInt : ∀ θ : ℝ, Integrable
      (fun z : ℝ => Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ)) Pi)
    (hWH : ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z in Ioi 0, Complex.exp (c*(z:ℂ))-1 ∂ν) *
        (((e:ℝ):ℂ)*c - ∫ z in Ioi 0, Complex.exp (-c*(z:ℂ))-1 ∂μ) =
        ∫ z, Complex.exp (c*(z:ℂ))-1-c*(z:ℂ) ∂Pi)
:
    ∀ x : ℝ, 0 < x →
        (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
          (∫⁻ t in Ioc 0 1, ENNReal.ofReal t ∂Pi) ∧
        (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi) ≤
          (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by
  sorry
