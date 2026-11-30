-- Prove2me | Theorems.hex_da.hex_62.Thm_LeanPool_K5MinorFreeChoosability_facePerm_fst
-- name    : LeanPool.K5MinorFreeChoosability.facePerm_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:08:52.1081+00:00
-- url     : https://prove2.me/theorems/da628603-2d5b-53e8-98a0-6fbbac063171
-- title:
--   K5 Minor Free Choosability: face Perm fst
-- statement:
--   The K5 Minor Free Choosability construction uses the face Perm fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L57-L58
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L57-L58

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ

theorem LeanPool.K5MinorFreeChoosability.facePerm_fst (d : G.Dart) : ((σ * dartSymm G) d).fst = d.snd := by sorry
