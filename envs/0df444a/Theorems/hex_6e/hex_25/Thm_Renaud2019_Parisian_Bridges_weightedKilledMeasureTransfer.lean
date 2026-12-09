-- Prove2me | Theorems.hex_6e.hex_25.Thm_Renaud2019_Parisian_Bridges_weightedKilledMeasureTransfer
-- name    : Renaud2019.Parisian.Bridges.weightedKilledMeasureTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:22.207577+00:00
-- url     : https://prove2.me/theorems/6e253247-0934-585c-98e1-f322f3b6056b
-- title:
--   Weighted killed measure tested against nonnegative functions
-- statement:
--   Identify the potential measure with a pushforward of the restricted time-path product, then change variables and apply Tonelli.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Function
open scoped ENNReal

theorem Renaud2019.Parisian.Bridges.weightedKilledMeasureTransfer {I Ω S : Type*} [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace S]
    (M : Measure I) [SFinite M] (P : Measure Ω) [SFinite P]
    (v : I × Ω → S) (hv : Measurable v)
    (D : Set (I × Ω)) (hD : MeasurableSet D)
    (d : I → ℝ≥0∞) (hd : Measurable d) (ν : Measure S)
    (hν : ∀ A : Set S, MeasurableSet A →
      ν A = ∫⁻ t, d t * P {w | (t,w) ∈ D ∧ v (t,w) ∈ A} ∂M)
    (g : S → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t, d t * (∫⁻ w in {w | (t,w) ∈ D}, g (v (t,w)) ∂P) ∂M) = ∫⁻ z, g z ∂ν := by sorry
