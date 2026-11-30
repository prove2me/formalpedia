-- Prove2me | Theorems.hex_a7.hex_77.Thm_Komlos_card_Icc_neg
-- name    : Komlos.card_Icc_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:31:01.235368+00:00
-- url     : https://prove2.me/theorems/a7775872-e639-5a89-b7e0-b46ee0e72a99
-- title:
--   Komlos: card Icc neg
-- statement:
--   The Komlos construction uses the card Icc neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L59-L61
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L59-L61

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.card_Icc_neg (M : ℕ) : #(Icc (-(M : ℤ)) M) = 2 * M + 1 := by sorry
