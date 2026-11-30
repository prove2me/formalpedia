-- Prove2me | Theorems.hex_64.hex_84.Thm_Erdos274_SevenJoin_vec_head_add_vec_loc
-- name    : Erdos274.SevenJoin.vec_head_add_vec_loc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:56.015831+00:00
-- url     : https://prove2.me/theorems/6484906c-4c68-4f5e-8a2c-12e0cf2bf764
-- title:
--   Seven Join: vec head add vec loc
-- statement:
--   **`v(dⱼ) = v(hⱼ) + v(ℓⱼ)`**: the index vector splits into head and local
--   parts.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L130-L135
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L130-L135

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}

theorem Erdos274.SevenJoin.vec_head_add_vec_loc (hsm : Smooth q (Nat.card G)) (j : κ) :
    vec q (head C F j) + vec q (loc C F j) = vec q ((C.parts j).index) := by sorry
