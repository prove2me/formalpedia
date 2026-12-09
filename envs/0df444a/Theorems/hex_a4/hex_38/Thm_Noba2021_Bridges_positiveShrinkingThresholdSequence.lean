-- Prove2me | Theorems.hex_a4.hex_38.Thm_Noba2021_Bridges_positiveShrinkingThresholdSequence
-- name    : Noba2021.Bridges.positiveShrinkingThresholdSequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:53:56.018971+00:00
-- url     : https://prove2.me/theorems/a43860cf-acf3-5320-8ee7-a4b06fb76ac2
-- title:
--   Positive levels below the barrier decrease to zero
-- statement:
--   Use the reciprocal of the shifted natural index.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.positiveShrinkingThresholdSequence (a : ℝ) (ha : 0 < a) :
    ∃ l : ℕ → ℝ, Antitone l ∧ (∀ n, l n ∈ Ioo 0 a) ∧ Tendsto l atTop (𝓝 0) := by sorry
