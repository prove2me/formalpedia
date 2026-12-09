-- Prove2me | Theorems.hex_79.hex_65.Thm_Noba2021_Bridges_clockOrderFromRestartDisplacement
-- name    : Noba2021.Bridges.clockOrderFromRestartDisplacement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:29:46.917458+00:00
-- url     : https://prove2.me/theorems/7965386c-b22f-5573-a99d-2a8bd46c6600
-- title:
--   Ordering of alternating extended restart clocks
-- statement:
--   Each finite restart adds a nonnegative extended duration, and an infinite anchor stays infinite, so the two interlacing clock sequences are almost surely nondecreasing.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.clockOrderFromRestartDisplacement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → WithTop ℝ≥0)
    (hTopD : ∀ i ω, U i ω = ⊤ → D i ω = ⊤)
    (hTopU : ∀ i ω, D i ω = ⊤ → U (i+1) ω = ⊤)
    (hD : ∀ i, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, U i ω = (s:WithTop ℝ≥0) →
      ∃ Δ : ℝ≥0∞, (D i ω:ℝ≥0∞)=(s:ℝ≥0∞)+Δ)
    (hU : ∀ i, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, D i ω = (s:WithTop ℝ≥0) →
      ∃ Δ : ℝ≥0∞, (U (i+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+Δ) :
    ∀ᵐ ω ∂P, (∀ i, U i ω ≤ D i ω ∧ D i ω ≤ U (i+1) ω) ∧
      Monotone (fun i => U i ω) ∧ Monotone (fun i => D i ω) := by sorry
