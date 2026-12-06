-- Prove2me | Theorems.hex_7a.hex_93.Thm_Kyprianou_Ch09_AppellLane_windowPowerMomentEnvelope
-- name    : Kyprianou.Ch09.AppellLane.windowPowerMomentEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T02:58:01.065867+00:00
-- url     : https://prove2.me/theorems/7a9358b7-3112-5302-840b-c8982fe4a75a
-- title:
--   Moment bound over a random number of windows
-- statement:
--   Apply the power-mean inequality to finitely many nonnegative window bounds and integrate against the count law; no independence of windows is required.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal BigOperators

/-- The power moment of an upper envelope over a random number of unit
windows follows from a uniform unit-window moment bound and the count
moment. Independence of the windows is unnecessary. -/

theorem Kyprianou.Ch09.AppellLane.windowPowerMomentEnvelope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℕ) [SFinite μ]
    (Z : Ω × ℕ → ℝ) (hZ : Measurable Z) (hZ0 : ∀ p, 0 ≤ Z p)
    (H : ℕ → Ω → ℝ) (n : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (hH0 : ∀ k, ∀ᵐ w ∂P, 0 ≤ H k w)
    (hHint : ∀ k, Integrable (fun w => H k w ^ n) P)
    (hHmean : ∀ k, (∫ w, H k w ^ n ∂P) ≤ C)
    (hbound : ∀ m : ℕ, ∀ᵐ w ∂P, Z (w,m) ≤ ∑ k ∈ Finset.range (m+1), H k w)
    (hcount : (∫⁻ m, ENNReal.ofReal (((m : ℝ)+1)^n) ∂μ) < ⊤) :
    Integrable (fun p => Z p ^ n) (P.prod μ) := by sorry
