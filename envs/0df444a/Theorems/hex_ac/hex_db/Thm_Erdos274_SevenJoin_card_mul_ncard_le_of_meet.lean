-- Prove2me | Theorems.hex_ac.hex_db.Thm_Erdos274_SevenJoin_card_mul_ncard_le_of_meet
-- name    : Erdos274.SevenJoin.card_mul_ncard_le_of_meet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:44:16.899559+00:00
-- url     : https://prove2.me/theorems/acdbf062-7c30-598c-8ba1-2bbec3f8dc94
-- title:
--   Seven Join: card mul ncard le of meet
-- statement:
--   If every part meeting `Ω` belongs to `T`, its preimage is covered by the
--   cells of `T`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L73-L93
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L73-L93

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.SevenJoin
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
variable (C : Group.ExactCovering G κ) (F : Subgroup G)

theorem Erdos274.SevenJoin.card_mul_ncard_le_of_meet (Ω : Set (G ⧸ F)) (T : Finset κ)
    (hT : ∀ j, ∀ δ ∈ Ω, δ ∈ QuotientShadow.shadow C F j → j ∈ T) :
    Nat.card F * Ω.ncard ≤ ∑ j ∈ T, Nat.card (C.parts j) := by sorry
