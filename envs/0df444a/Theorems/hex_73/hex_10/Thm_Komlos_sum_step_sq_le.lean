-- Prove2me | Theorems.hex_73.hex_10.Thm_Komlos_sum_step_sq_le
-- name    : Komlos.sum_step_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:03.226801+00:00
-- url     : https://prove2.me/theorems/7310c69b-24cb-42cc-8e39-2d4ceb2920dd
-- title:
--   Komlos: sum step sq le
-- statement:
--   The steps of the tent are bounded by `1` and supported on `2 * M` points.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L111-L122
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L111-L122

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_step_sq_le (M : ℕ) (s : Finset ℤ) : ∑ j ∈ s, step M j ^ 2 ≤ 2 * M := by sorry
