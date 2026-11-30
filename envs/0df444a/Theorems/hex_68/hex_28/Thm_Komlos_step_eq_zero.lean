-- Prove2me | Theorems.hex_68.hex_28.Thm_Komlos_step_eq_zero
-- name    : Komlos.step_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:19:55.919875+00:00
-- url     : https://prove2.me/theorems/682800ad-8c4a-4935-8e03-2284c88fd4ae
-- title:
--   Komlos: step eq zero
-- statement:
--   The Komlos construction uses the step eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L106-L108
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L106-L108

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.step_eq_zero {M : ℕ} {j : ℤ} (h : j ∉ Icc (1 - (M : ℤ)) M) : step M j = 0 := by sorry
