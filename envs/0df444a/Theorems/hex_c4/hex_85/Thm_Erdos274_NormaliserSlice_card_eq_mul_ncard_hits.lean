-- Prove2me | Theorems.hex_c4.hex_85.Thm_Erdos274_NormaliserSlice_card_eq_mul_ncard_hits
-- name    : Erdos274.NormaliserSlice.card_eq_mul_ncard_hits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:41.939857+00:00
-- url     : https://prove2.me/theorems/c4858ae7-92c2-5fbe-9cc5-c827e3326b00
-- title:
--   Normaliser Slice: card eq mul ncard hits
-- statement:
--   `|Hᵢ| = |Hᵢ ⊓ N| · (number of slices met)`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L105-L117
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L105-L117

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

theorem Erdos274.NormaliserSlice.card_eq_mul_ncard_hits (i : ι) :
    Nat.card (C.parts i) =
      Nat.card (C.parts i ⊓ N : Subgroup G) * {δ : G ⧸ N | (piece C N i δ).Nonempty}.ncard := by sorry
