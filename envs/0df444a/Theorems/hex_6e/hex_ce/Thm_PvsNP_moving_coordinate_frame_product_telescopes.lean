-- Prove2me | Theorems.hex_6e.hex_ce.Thm_PvsNP_moving_coordinate_frame_product_telescopes
-- name    : PvsNP.moving_coordinate_frame_product_telescopes
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:55:21.463742+00:00
-- url     : https://prove2.me/theorems/6ece82b2-7167-59d4-9cde-0ff0bf70095a
-- title:
--   Moving coordinate frames telescope in an ordered product
-- statement:
--   Consider consecutive actions in a monoid with a separately chosen unit at each time. Multiply each old action on the left by the inverse unit at its starting time and on the right by the unit at its ending time. The ordered product of all modified actions equals the ordered product of the old actions with just the inverse initial unit and the final unit at the two ends.
-- source:
--   Cancellation of adjacent units in a chronological product.

import Mathlib

theorem PvsNP.moving_coordinate_frame_product_telescopes {S : Type} [Monoid S]
    (frame : ℕ → Sˣ) (action : ℕ → S) (start count : ℕ) :
    ((List.range' start count).map fun t =>
      ((frame t)⁻¹ : Sˣ).val * action t * (frame (t+1)).val).prod =
      ((frame start)⁻¹ : Sˣ).val *
        ((List.range' start count).map action).prod * (frame (start+count)).val := by
  sorry
