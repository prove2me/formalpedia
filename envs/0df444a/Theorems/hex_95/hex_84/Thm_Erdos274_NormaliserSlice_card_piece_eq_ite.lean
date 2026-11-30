-- Prove2me | Theorems.hex_95.hex_84.Thm_Erdos274_NormaliserSlice_card_piece_eq_ite
-- name    : Erdos274.NormaliserSlice.card_piece_eq_ite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:40.791794+00:00
-- url     : https://prove2.me/theorems/9584f780-17c7-4f6f-aba7-8556395087ca
-- title:
--   Normaliser Slice: card piece eq ite
-- statement:
--   A piece has `|Hᵢ ⊓ N|` points if nonempty and none otherwise.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L82-L87
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L82-L87

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (N : Subgroup G)

theorem Erdos274.NormaliserSlice.card_piece_eq_ite (i : ι) (δ : G ⧸ N) [Decidable (piece C N i δ).Nonempty] :
    (piece C N i δ).card =
      if (piece C N i δ).Nonempty then Nat.card (C.parts i ⊓ N : Subgroup G) else 0 := by sorry
