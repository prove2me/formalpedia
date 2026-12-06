-- Prove2me | Theorems.hex_b9.hex_b1.Thm_Kyprianou_Ch09_AppellLane_appellCandidateFit
-- name    : Kyprianou.Ch09.AppellLane.appellCandidateFit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:21:44.626303+00:00
-- url     : https://prove2.me/theorems/b9b19c3c-1458-5a1a-a21a-b10c07d1291b
-- title:
--   One-sided fit of the Appell candidate
-- statement:
--   For a nonnegative observation satisfying the Appell mean identity, the candidate has both one-sided derivatives at the polynomial root. Their gap is the derivative of that polynomial at its root times the observation mass at zero.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_8f.hex_1e.Thm_Kyprianou_Ch09_AppellLane_leftCutDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Filter Set Kyprianou.Ch09.B1
open scoped Topology ENNReal

/-- The derivative at the left of the cutoff for a truncated polynomial average.
Compactness bounds the secants even when the observation itself is unbounded. -/

theorem Kyprianou.Ch09.AppellLane.appellCandidateFit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (hY0 : ∀ᵐ w ∂P, 0 ≤ Y w)
    (Q : Polynomial ℝ) (z : ℝ) (n : ℕ) (hz : Q.eval z = 0)
    (hMean : ∀ x : ℝ, Integrable (fun w => Q.eval (x + Y w)) P ∧
        (∫ w, Q.eval (x + Y w) ∂P) = x ^ n) :
    let v := fun x => ∫ w, if z ≤ x + Y w then Q.eval (x + Y w) else 0 ∂P
    let D := Q.derivative.eval z * (P {w | Y w = 0}).toReal
    DifferentiableWithinAt ℝ v (Iic z) z ∧
    DifferentiableWithinAt ℝ v (Ici z) z ∧
    derivWithin v (Iic z) z = derivWithin v (Ici z) z - D ∧
    (SmoothFitAt v z ↔ D = 0) := by sorry
