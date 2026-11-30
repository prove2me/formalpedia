-- Prove2me | Theorems.hex_56.hex_07.Thm_Komlos_support_gridF_subset
-- name    : Komlos.support_gridF_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:37:01.726314+00:00
-- url     : https://prove2.me/theorems/5607001c-7a22-45aa-aaf5-e56ccde9d465
-- title:
--   Komlos: support grid F subset
-- statement:
--   The Komlos construction uses the support grid F subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L50-L55
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L50-L55

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.support_gridF_subset (N : ℕ) :
    Function.support (gridF N) ⊆ Icc (-(gridM N : ℤ)) (gridM N) := by sorry
