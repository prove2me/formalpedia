-- Prove2me | Theorems.hex_96.hex_af.Thm_Noba2018_Periodic_Bridges_read_clock_from_count_path
-- name    : Noba2018.Periodic.Bridges.read_clock_from_count_path
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:11:03.222748+00:00
-- url     : https://prove2.me/theorems/96af3f59-423b-590d-9543-d585aa528826
-- title:
--   Recover clock arrival times measurably from count paths
-- statement:
--   Use rational time threshold events to recover the increasing arrival sequence measurably from the observation count.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.read_clock_from_count_path :
    ∃ D : (ℝ≥0 → ℕ) → ℕ → ℝ≥0, Measurable D ∧
      ∀ (c : ℝ≥0 → ℕ) (u : ℕ → ℝ≥0),
        (∀ n t, u n ≤ t ↔ n < c t) → D c = u := by sorry
