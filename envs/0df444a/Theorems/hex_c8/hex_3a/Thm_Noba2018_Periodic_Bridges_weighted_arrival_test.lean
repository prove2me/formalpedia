-- Prove2me | Theorems.hex_c8.hex_3a.Thm_Noba2018_Periodic_Bridges_weighted_arrival_test
-- name    : Noba2018.Periodic.Bridges.weighted_arrival_test
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:04.586648+00:00
-- url     : https://prove2.me/theorems/c83a003c-bfb8-56cf-85e7-ca02af20acd9
-- title:
--   Discounted arrival law against a stopped-history test
-- statement:
--   Discounted arrival law against a stopped-history test.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal _root_.Classical
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.weighted_arrival_test {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (K : Measure E) (Y : Ω → E) (hmY : Measurable Y)
    (w : Ω → ℝ≥0∞) (hmw : Measurable w)
    (hK : ∀ A : Set E, MeasurableSet A → K A = ∫⁻ ω, if Y ω ∈ A then w ω else 0 ∂P) :
    ∀ f : E → ℝ≥0∞, Measurable f → (∫⁻ y, f y ∂K) = ∫⁻ ω, w ω*f (Y ω) ∂P := by sorry
