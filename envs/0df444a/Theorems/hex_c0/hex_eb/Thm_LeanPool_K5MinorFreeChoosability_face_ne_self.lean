-- Prove2me | Theorems.hex_c0.hex_eb.Thm_LeanPool_K5MinorFreeChoosability_face_ne_self
-- name    : LeanPool.K5MinorFreeChoosability.face_ne_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:08:54.808583+00:00
-- url     : https://prove2.me/theorems/c0ebc0bf-e0a9-5597-ac18-4cb8daf6e54e
-- title:
--   K5 Minor Free Choosability: face ne self
-- statement:
--   The K5 Minor Free Choosability construction uses the face ne self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L60-L63
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L60-L63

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

theorem LeanPool.K5MinorFreeChoosability.face_ne_self (d : G.Dart) : (σ * dartSymm G) d ≠ d := by sorry
