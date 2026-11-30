-- Prove2me | Theorems.hex_91.hex_f6.Thm_Komlos_split_mono
-- name    : Komlos.split_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:56:55.451851+00:00
-- url     : https://prove2.me/theorems/91f61eef-248b-5e21-aeff-92e955ff200e
-- title:
--   Komlos: split mono
-- statement:
--   The Komlos construction uses the split mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L152-L161
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L152-L161

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
omit [Module ℝ E]

theorem Komlos.split_mono (v : E) {P Q : E →₀ ℝ} (h : P ≤ Q) : split v P ≤ split v Q := by sorry
