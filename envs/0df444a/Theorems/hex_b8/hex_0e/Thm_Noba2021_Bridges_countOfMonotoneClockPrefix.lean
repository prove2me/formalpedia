-- Prove2me | Theorems.hex_b8.hex_0e.Thm_Noba2021_Bridges_countOfMonotoneClockPrefix
-- name    : Noba2021.Bridges.countOfMonotoneClockPrefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:53:56.636905+00:00
-- url     : https://prove2.me/theorems/b80e2707-bf87-503d-82e9-02cc775e9448
-- title:
--   Exact finite count before a locally finite chronological clock
-- statement:
--   The first clock beyond the time horizon separates all counted events from later events and identifies the count with its index.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.countOfMonotoneClockPrefix (T : ℕ → WithTop ℝ≥0) (hT : Monotone T) (t : ℝ≥0)
    (hf : ∃ n : ℕ, (t:WithTop ℝ≥0)<T n) :
    ∃ k : ℕ, (∀ n<k, T n≤(t:WithTop ℝ≥0)) ∧ (∀ n≥k, (t:WithTop ℝ≥0)<T n) ∧
      (∑' n, if T n≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0)=(k:ℝ≥0∞) := by sorry
