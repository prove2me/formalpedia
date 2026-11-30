-- Prove2me | Theorems.hex_52.hex_90.Thm_Komlos_snd_eq_zero_or_one_of_mem_support_split
-- name    : Komlos.snd_eq_zero_or_one_of_mem_support_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:54:12.776444+00:00
-- url     : https://prove2.me/theorems/529049d2-538b-4bea-883a-12d47bf431f4
-- title:
--   Komlos: snd eq zero or one of mem support split
-- statement:
--   The Komlos construction uses the snd eq zero or one of mem support split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L83-L87
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L83-L87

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

theorem Komlos.snd_eq_zero_or_one_of_mem_support_split {v : E} {P : E →₀ ℝ} {y : E × ℝ}
    (hy : y ∈ (split v P).support) : y.2 = 0 ∨ y.2 = 1 := by sorry
