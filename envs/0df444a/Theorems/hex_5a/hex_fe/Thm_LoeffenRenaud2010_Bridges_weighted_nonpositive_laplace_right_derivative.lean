-- Prove2me | Theorems.hex_5a.hex_fe.Thm_LoeffenRenaud2010_Bridges_weighted_nonpositive_laplace_right_derivative
-- name    : LoeffenRenaud2010.Bridges.weighted_nonpositive_laplace_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:20:02.054503+00:00
-- url     : https://prove2.me/theorems/5afed12c-baea-5bf8-aee1-9b609417d198
-- title:
--   Weighted nonpositive Laplace transform differentiates at zero from the right
-- statement:
--   For nonpositive outcomes and weights between zero and one, the damped difference quotient is dominated by the integrable weighted outcome. This extracts the expected discounted deficit from the lower-exit transform.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.weighted_nonpositive_laplace_right_derivative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Y w : Ω → ℝ)
    (hY : Measurable Y) (hw : Measurable w)
    (hYnonpos : ∀ᵐ a ∂P, Y a ≤ 0)
    (hwunit : ∀ᵐ a ∂P, w a ∈ Icc 0 1)
    (hwY : Integrable (fun a => w a * Y a) P) :
    HasDerivWithinAt (fun θ : ℝ => ∫ a, w a * Real.exp (θ * Y a) ∂P)
      (∫ a, w a * Y a ∂P) (Ici 0) 0 := by
  sorry
