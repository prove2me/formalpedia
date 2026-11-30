-- Prove2me | Theorems.hex_7d.hex_3d.Thm_LeanPool_K5MinorFreeChoosability_face_face_ne_self
-- name    : LeanPool.K5MinorFreeChoosability.face_face_ne_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:09:51.296406+00:00
-- url     : https://prove2.me/theorems/7d3d953c-5eb6-49fc-ac89-23f804ab2c94
-- title:
--   K5 Minor Free Choosability: face face ne self
-- statement:
--   The K5 Minor Free Choosability construction uses the face face ne self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L65-L88
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L65-L88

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

theorem LeanPool.K5MinorFreeChoosability.face_face_ne_self [Finite V] (hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u})
    (d : G.Dart) : (σ * dartSymm G) ((σ * dartSymm G) d) ≠ d := by sorry
