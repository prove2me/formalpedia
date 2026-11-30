-- Prove2me | Theorems.hex_78.hex_19.Thm_Komlos_sum_tent
-- name    : Komlos.sum_tent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:18:52.331051+00:00
-- url     : https://prove2.me/theorems/78192766-1845-4c84-a1ca-6e0ad786f995
-- title:
--   Komlos: sum tent
-- statement:
--   The Komlos construction uses the sum tent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L79-L86
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L79-L86

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_tent (M : ℕ) : ∑ j ∈ Icc (-(M : ℤ)) M, tent M j = (M : ℝ) ^ 2 := by sorry
