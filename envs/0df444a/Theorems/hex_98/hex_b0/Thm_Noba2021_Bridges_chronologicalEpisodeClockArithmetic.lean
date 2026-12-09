-- Prove2me | Theorems.hex_98.hex_b0.Thm_Noba2021_Bridges_chronologicalEpisodeClockArithmetic
-- name    : Noba2021.Bridges.chronologicalEpisodeClockArithmetic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:52:45.846389+00:00
-- url     : https://prove2.me/theorems/98b02ef2-cdfe-5dac-a511-74817c1674fa
-- title:
--   Finite and infinite restarted clock arithmetic
-- statement:
--   A finite horizon before an absolute restarted clock lies before its relative delay; a finite absolute stop identifies a finite relative delay.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.chronologicalEpisodeClockArithmetic (s : ℝ≥0) (δ T : WithTop ℝ≥0) (hT : T=(s:WithTop ℝ≥0)+δ) :
    (∀ u : ℝ≥0, s≤u → (u:WithTop ℝ≥0)<T → ((u-s:ℝ≥0):WithTop ℝ≥0)<δ) ∧
    (∀ v : ℝ≥0, T=(v:WithTop ℝ≥0) →
      ∃ d : ℝ≥0, δ=(d:WithTop ℝ≥0) ∧ v=s+d) := by sorry
