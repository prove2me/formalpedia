-- Prove2me | Theorems.hex_79.hex_29.Thm_Erdos274_NormaliserSlice_ncard_hits_le_index
-- name    : Erdos274.NormaliserSlice.ncard_hits_le_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:36.015788+00:00
-- url     : https://prove2.me/theorems/792979bb-300c-4be8-90d6-d2e5529d19c8
-- title:
--   Normaliser Slice: ncard hits le index
-- statement:
--   The number of slices met by a part is at most `[G : N]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L120-L125
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L120-L125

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

theorem Erdos274.NormaliserSlice.ncard_hits_le_index (i : ι) :
    {δ : G ⧸ N | (piece C N i δ).Nonempty}.ncard ≤ N.index := by sorry
