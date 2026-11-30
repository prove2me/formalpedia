-- Prove2me | Theorems.hex_6d.hex_20.Thm_Komlos_abs_tent_sub_le
-- name    : Komlos.abs_tent_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:14:02.756431+00:00
-- url     : https://prove2.me/theorems/6d2017a7-ea56-4949-889a-b9a858b0a3ab
-- title:
--   Komlos: abs tent sub le
-- statement:
--   The tent function is `1`-Lipschitz.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L51-L53
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L51-L53

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.abs_tent_sub_le (M : ℕ) (j k : ℤ) : |tent M j - tent M k| ≤ |(j : ℝ) - (k : ℝ)| := by sorry
