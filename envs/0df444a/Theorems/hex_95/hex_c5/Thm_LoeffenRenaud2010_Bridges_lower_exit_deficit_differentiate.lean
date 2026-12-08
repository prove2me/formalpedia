-- Prove2me | Theorems.hex_95.hex_c5.Thm_LoeffenRenaud2010_Bridges_lower_exit_deficit_differentiate
-- name    : LoeffenRenaud2010.Bridges.lower_exit_deficit_differentiate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:29:12.955766+00:00
-- url     : https://prove2.me/theorems/95c5fdad-9899-5661-afb4-b1473e1875bd
-- title:
--   Differentiating the lower-exit transform gives the deficit formula
-- statement:
--   Identify right derivatives on the positive strip; the product rule supplies the triangular scale integral and the quotient rule supplies the scale-root coefficient.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_00.hex_e2.Thm_LoeffenRenaud2010_Bridges_esscher_exit_deficit_right_derivative
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.lower_exit_deficit_differentiate (A ψ W : ℝ → ℝ) (x q φ μ deficit : ℝ)
    (hx : 0 ≤ x) (hφ : 0 < φ) (hψ0 : ψ 0 = 0)
    (hψ : HasDerivWithinAt ψ μ (Ici 0) 0)
    (hW : IntervalIntegrable W volume 0 x)
    (hWy : IntervalIntegrable (fun y : ℝ => y * W y) volume 0 x)
    (hWindow : HasDerivWithinAt
      (fun θ : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (θ*(-y))*W y)
      (∫ y in (0 : ℝ)..x, (-y)*W y) (Ici 0) 0)
    (hA : HasDerivWithinAt A deficit (Ici 0) 0)
    (hStrip : ∀ θ : ℝ, 0 ≤ θ → θ < φ →
      A θ =
        Real.exp (θ*x) * (1 + (q-ψ θ) * ∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) -
        (q-ψ θ)/(φ-θ)*W x) :
    deficit =
      x - μ * (∫ y in (0 : ℝ)..x, W y) +
        q * (∫ y in (0 : ℝ)..x, (x-y)*W y) - (q-φ*μ)/φ^2*W x := by
  sorry
