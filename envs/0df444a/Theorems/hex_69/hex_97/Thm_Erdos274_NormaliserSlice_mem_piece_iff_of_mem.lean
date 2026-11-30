-- Prove2me | Theorems.hex_69.hex_97.Thm_Erdos274_NormaliserSlice_mem_piece_iff_of_mem
-- name    : Erdos274.NormaliserSlice.mem_piece_iff_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:42.580174+00:00
-- url     : https://prove2.me/theorems/6997bcf1-f62c-5c3f-a055-ce371275c870
-- title:
--   Normaliser Slice: mem piece iff of mem
-- statement:
--   A point of a piece translates the piece onto `Hᵢ ⊓ N`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L44-L62
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L44-L62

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

theorem Erdos274.NormaliserSlice.mem_piece_iff_of_mem {i : ι} {δ : G ⧸ N} {x₀ x : G}
    (h₀ : x₀ ∈ piece C N i δ) :
    x ∈ piece C N i δ ↔ x₀⁻¹ * x ∈ C.parts i ⊓ N := by sorry
