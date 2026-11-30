-- Prove2me | Theorems.hex_54.hex_5f.Thm_Komlos_mk_zero_mem_support_split
-- name    : Komlos.mk_zero_mem_support_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:55:03.929453+00:00
-- url     : https://prove2.me/theorems/545f0c86-ed00-4a14-8df6-2bf70d5e765f
-- title:
--   Komlos: mk zero mem support split
-- statement:
--   The Komlos construction uses the mk zero mem support split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L90-L93
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L90-L93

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

theorem Komlos.mk_zero_mem_support_split {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v x : E) :
    (x, 0) ∈ (split v P).support ↔ x + v ∈ P.support ∨ x - v ∈ P.support := by sorry
