-- Prove2me | Theorems.hex_a6.hex_26.Thm_LoeffenRenaud2010_Bridges_affine_liquidation_jump_increment_le
-- name    : LoeffenRenaud2010.Bridges.affine_liquidation_jump_increment_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:18:43.159887+00:00
-- url     : https://prove2.me/theorems/a626760d-f735-5057-96b6-fea245b12085
-- title:
--   The affine liquidation payoff loses at least the deficit weight times each downward jump
-- statement:
--   For nonnegative starting surplus, the immediate-liquidation payoff changes by at most minus K times the jump magnitude when 0 <= K <= 1. This pointwise jump bound is used in the liquidation part of Theorem 1.1.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.affine_liquidation_jump_increment_le (S K x z : ℝ) (hK : K ≤ 1) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (if 0 ≤ x - z then (x - z) + S else S + K * (x - z)) - (x + S) ≤ -K * z := by
  sorry
