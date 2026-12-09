-- Prove2me | Theorems.hex_6e.hex_99.Thm_Noba2021_Bridges_finiteJumpAveragedPayoff
-- name    : Noba2021.Bridges.finiteJumpAveragedPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:49:01.20742+00:00
-- url     : https://prove2.me/theorems/6e99f8a0-ad33-580d-9295-02b9db4cc951
-- title:
--   Averaging a bounded monotone payoff over a mark law has at most countably many discontinuities
-- statement:
--   Integration preserves monotonicity and truncation to an interval adds only the two endpoints.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finiteJumpAveragedPayoff (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hf : Monotone f ∨ Antitone f) (h01 : ∀ t, f t ∈ Icc 0 1) (a : ℝ) :
    let g (t : ℝ) := (Ioo 0 a).indicator (fun y => ∫ z, f (y+z) ∂μ) t
    Measurable g ∧ (∀ t, ‖g t‖ ≤ 1) ∧ {t | ¬ ContinuousAt g t}.Countable := by sorry
