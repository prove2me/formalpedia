-- Prove2me | Theorems.hex_80.hex_f3.Thm_DiscreteTiling_TileSet_reindex_subtypeEquivRight
-- name    : DiscreteTiling.TileSet.reindex_subtypeEquivRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T06:13:45.691821+00:00
-- url     : https://prove2.me/theorems/80f39540-5a10-495f-8a40-709a09565bbf
-- title:
--   Tile Set: reindex subtype Equiv Right
-- statement:
--   The Tile Set construction uses the reindex subtype Equiv Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jsm28/AperiodicMonotilesLean/blob/b98c45401bd7d9017175ab2dc20cc8759e2b7c4b/AM/Mathlib/Combinatorics/Tiling/Patch.lean#L68-L70
-- source:
--   https://github.com/jsm28/AperiodicMonotilesLean/blob/b98c45401bd7d9017175ab2dc20cc8759e2b7c4b/AM/Mathlib/Combinatorics/Tiling/Patch.lean#L68-L70

module
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
public import Definitions.hex_81.hex_cc.Def_AM_Mathlib_Combinatorics_Tiling_TileSetCard
public import Definitions.hex_99.hex_e4.Def_AM_Mathlib_Combinatorics_Tiling_Patch
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Cardinal Pointwise
variable {G X ιₚ ιₜ ιₜ' Eᵤ : Type*} [Group G] [MulAction G X] {ps : Protoset G X ιₚ}
universe u
variable {ιᵤ ιᵤ' : Type u} [EquivLike Eᵤ ιᵤ' ιᵤ]
open DiscreteTiling.TileSet

theorem DiscreteTiling.TileSet.reindex_subtypeEquivRight (t : TileSet ps ιₜ) {p q : ιₜ → Prop} (h : ∀ i, q i ↔ p i) :
    (t.subtype p).reindex (Equiv.subtypeEquivRight h) = t.subtype q := by sorry
