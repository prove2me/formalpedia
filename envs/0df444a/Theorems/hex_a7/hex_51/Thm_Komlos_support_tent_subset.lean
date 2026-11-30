-- Prove2me | Theorems.hex_a7.hex_51.Thm_Komlos_support_tent_subset
-- name    : Komlos.support_tent_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:13:48.680056+00:00
-- url     : https://prove2.me/theorems/a7515330-ade2-47a0-9a92-48cfeea9b77e
-- title:
--   Komlos: support tent subset
-- statement:
--   The Komlos construction uses the support tent subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L45-L48
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L45-L48

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.support_tent_subset (M : ℕ) : Function.support (tent M) ⊆ Icc (-(M : ℤ)) M := by sorry
