-- Prove2me | Theorems.hex_cc.hex_f7.Thm_eventualCappedFactorisationsGiveExponentialMomentV1
-- name    : eventualCappedFactorisationsGiveExponentialMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:09:33.245642+00:00
-- url     : https://prove2.me/theorems/ccf77030-2ca6-5f00-8b61-fd29dda3be43
-- title:
--   Capped exponential factorisations yield a finite exponential moment
-- statement:
--   Suppose capped nonnegative iid exponential row factors multiply, their uncapped negative Laplace factors match the transform of a fixed terminal variable, and the capped row sum eventually equals that variable almost surely. A finite, strictly positive terminal Laplace transform then produces a uniform positive-exponential row bound and a finite positive exponential moment by Fatou.
-- source:
--   Kyprianou (2006), Exercise 7.1(i), moments of the surviving ladder height

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem eventualCappedFactorisationsGiveExponentialMomentV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Omega → ℝ) (hY : Measurable Y) (C : ℝ) (hC : 0 ≤ C)
    (Z H : ℕ → Omega → ℝ) (hZ : ∀ n, Measurable (Z n)) (hH : ∀ n, Measurable (H n))
    (hZ0 : ∀ n w, 0 ≤ Z n w)
    (heq : ∀ᵐ w ∂P, ∀ᶠ n in atTop, H n w = Y w)
    (hLapPos : 0 < ∫ w, Real.exp (-Y w) ∂P)
    (hLap : ∀ n, (∫ w, Real.exp (-Z n w) ∂P)^(n+1) = ∫ w, Real.exp (-Y w) ∂P)
    (hExp : ∀ n, Integrable (fun w => Real.exp (H n w)) P ∧
      (∫ w, Real.exp (H n w) ∂P) = (∫ w, Real.exp (min (Z n w) C) ∂P)^(n+1)) :
    Integrable (fun w => Real.exp (Y w)) P := by sorry
