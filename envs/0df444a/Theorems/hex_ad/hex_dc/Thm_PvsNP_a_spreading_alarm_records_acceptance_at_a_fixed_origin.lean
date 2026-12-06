-- Prove2me | Theorems.hex_ad.hex_dc.Thm_PvsNP_a_spreading_alarm_records_acceptance_at_a_fixed_origin
-- name    : PvsNP.a_spreading_alarm_records_acceptance_at_a_fixed_origin
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:57.454145+00:00
-- url     : https://prove2.me/theorems/addc8845-41f8-511a-81bd-7a324ffb9d23
-- title:
--   A spreading alarm records bounded acceptance at a fixed origin
-- statement:
--   Start with the alarm off on a line. At each tick it retains its value, receives alarms from adjacent cells, and is set by a local acceptance event. If every acceptance event at time s occurs by time T and within distance s of the origin, the alarm at the origin at time 2T+1 is on exactly when an acceptance event occurred.
-- source:
--   Sticky acceptance flags for local simulation of a bounded deterministic computation.

import Mathlib

theorem PvsNP.a_spreading_alarm_records_acceptance_at_a_fixed_origin (accepts alarm : ℕ → ℤ → Prop)
    (initial : ∀ p, ¬ alarm 0 p)
    (step : ∀ t p, alarm (t + 1) p ↔
      alarm t p ∨ alarm t (p - 1) ∨ alarm t (p + 1) ∨ accepts t p)
    (bound : ℕ)
    (events : ∀ s q, accepts s q → s ≤ bound ∧ |q| ≤ (s : ℤ)) :
    alarm (2 * bound + 1) 0 ↔ ∃ s q, accepts s q := by sorry
