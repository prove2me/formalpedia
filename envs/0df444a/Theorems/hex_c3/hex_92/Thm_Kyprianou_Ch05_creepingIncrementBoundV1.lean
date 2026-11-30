-- Prove2me | Theorems.hex_c3.hex_92.Thm_Kyprianou_Ch05_creepingIncrementBoundV1
-- name    : Kyprianou.Ch05.creepingIncrementBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:22.104143+00:00
-- url     : https://prove2.me/theorems/c3921240-fac5-4477-b973-c984f4cd4aae
-- title:
--   creepingIncrementBoundV1
-- statement:
--   The Markov sandwich bounds the change by one minus the gap probability.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingIncrementBoundV1 (a b c : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1)
    (hl : a * b ≤ c) (hu : c ≤ a * b + 1 - b) :
    |c - a| ≤ 1 - b := by sorry
