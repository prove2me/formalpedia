-- Prove2me | Theorems.hex_57.hex_89.Thm_LeanPool_K5MinorFreeChoosability_le_natCard_of_list
-- name    : LeanPool.K5MinorFreeChoosability.le_natCard_of_list
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:08:51.352139+00:00
-- url     : https://prove2.me/theorems/5789b6e6-1556-5d5a-83c5-d679b24c70f5
-- title:
--   K5 Minor Free Choosability: le nat Card of list
-- statement:
--   The K5 Minor Free Choosability construction uses the le nat Card of list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L32-L39
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L32-L39

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}

theorem LeanPool.K5MinorFreeChoosability.le_natCard_of_list {D : Type*} [Finite D] {P : D → Prop} (l : List D) (hl : l.Nodup)
    (hP : ∀ x ∈ l, P x) : l.length ≤ Nat.card {x // P x} := by sorry
