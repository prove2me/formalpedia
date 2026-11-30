-- Prove2me | Theorems.hex_d4.hex_4e.Thm_Komlos_Icc_neg_add_one
-- name    : Komlos.Icc_neg_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:15:49.109609+00:00
-- url     : https://prove2.me/theorems/d44e8a65-a180-421e-a80a-65cff4bf75ec
-- title:
--   Komlos: Icc neg add one
-- statement:
--   The Komlos construction uses the Icc neg add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L63-L65
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L63-L65

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.Icc_neg_add_one (M : ℕ) :
    Icc (-(M + 1 : ℤ)) (M + 1) = insert (-(M + 1 : ℤ)) (insert (M + 1 : ℤ) (Icc (-(M : ℤ)) M)) := by sorry
