-- Prove2me | Theorems.hex_b6.hex_79.Thm_LeanPool_K5MinorFreeChoosability_RIn_mono
-- name    : LeanPool.K5MinorFreeChoosability.RIn.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T02:09:25.267723+00:00
-- url     : https://prove2.me/theorems/b679cae4-fd60-558a-b848-57a9343044af
-- title:
--   RIn: mono
-- statement:
--   The RIn construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Reach.lean#L70-L73
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Reach.lean#L70-L73

module
public import Definitions.hex_b8.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Basic
public import Mathlib
public import Definitions.hex_36.hex_21.Def_LeanPool_K5MinorFreeChoosability_Reach
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
variable {W : Type*}
open LeanPool.K5MinorFreeChoosability.RIn
variable {G G' : SimpleGraph W} {s t : Set W} {a b c : W}

theorem LeanPool.K5MinorFreeChoosability.RIn.mono (h : RIn G s a b) (hG : G ≤ G') (hs : s ⊆ t) : RIn G' t a b := by sorry
