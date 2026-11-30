-- Prove2me | Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
-- name    : Komlos.tent_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:31:07.742939+00:00
-- url     : https://prove2.me/theorems/86127ea0-1333-4f53-aba3-5d5ed237cddc
-- title:
--   Komlos: tent neg
-- statement:
--   The Komlos construction uses the tent neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L33-L33
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L33-L33

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.tent_neg (M : ℕ) (j : ℤ) : tent M (-j) = tent M j := by sorry
