-- Prove2me | Theorems.hex_cf.hex_34.Thm_criticalExponentialMomentOfDominatingSupremumDivergesV1
-- name    : criticalExponentialMomentOfDominatingSupremumDivergesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:27.199853+00:00
-- url     : https://prove2.me/theorems/cf34824c-9c32-5d5e-b490-5a6961a3b215
-- title:
--   The critical exponential moment of the supremum is infinite
-- statement:
--   If a process drifts down and its exponentials at integer times all have unit mean, no finite critical moment of a dominating supremum is possible, by dominated convergence.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem criticalExponentialMomentOfDominatingSupremumDivergesV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (M : Ω → ℝ) (hM : AEMeasurable M P)
    (hX : ∀ n, AEMeasurable (X n) P)
    (hDom : ∀ᵐ w ∂P, ∀ n, X n w ≤ M w)
    (hDown : ∀ᵐ w ∂P, Tendsto (fun n => X n w) atTop atBot)
    (ν : ℝ) (hν : 0 < ν)
    (hMass : ∀ n, (∫ w, Real.exp (ν * X n w) ∂P) = 1) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (ν*M w)) ∂P) = ⊤ := by sorry
