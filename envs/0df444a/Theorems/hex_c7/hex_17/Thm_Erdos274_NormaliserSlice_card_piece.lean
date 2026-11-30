-- Prove2me | Theorems.hex_c7.hex_17.Thm_Erdos274_NormaliserSlice_card_piece
-- name    : Erdos274.NormaliserSlice.card_piece
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:38.910799+00:00
-- url     : https://prove2.me/theorems/c7178e1f-3e10-4226-8fc6-d1844abcbe12
-- title:
--   Normaliser Slice: card piece
-- statement:
--   A nonempty piece has exactly `|Hᵢ ⊓ N|` points.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L65-L79
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L65-L79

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

theorem Erdos274.NormaliserSlice.card_piece {i : ι} {δ : G ⧸ N} (hne : (piece C N i δ).Nonempty) :
    (piece C N i δ).card = Nat.card (C.parts i ⊓ N : Subgroup G) := by sorry
