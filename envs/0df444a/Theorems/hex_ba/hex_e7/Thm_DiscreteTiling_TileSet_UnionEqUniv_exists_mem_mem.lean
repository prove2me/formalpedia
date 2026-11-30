-- Prove2me | Theorems.hex_ba.hex_e7.Thm_DiscreteTiling_TileSet_UnionEqUniv_exists_mem_mem
-- name    : DiscreteTiling.TileSet.UnionEqUniv.exists_mem_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T05:57:07.877664+00:00
-- url     : https://prove2.me/theorems/bae7c54f-54d7-49aa-b6da-68d5ddc8ba16
-- title:
--   Union Eq Univ: exists mem mem
-- statement:
--   The Union Eq Univ construction uses the exists mem mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jsm28/AperiodicMonotilesLean/blob/b98c45401bd7d9017175ab2dc20cc8759e2b7c4b/AM/Mathlib/Combinatorics/Tiling/Function/Union.lean#L110-L114
-- source:
--   https://github.com/jsm28/AperiodicMonotilesLean/blob/b98c45401bd7d9017175ab2dc20cc8759e2b7c4b/AM/Mathlib/Combinatorics/Tiling/Function/Union.lean#L110-L114

module
public import Definitions.hex_67.hex_fd.Def_AM_Mathlib_Combinatorics_Tiling_Function_Basic
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Definitions.hex_92.hex_b8.Def_AM_Mathlib_Combinatorics_Tiling_Function_Union
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ ιₜ' : Type*}
open DiscreteTiling.TileSet

theorem DiscreteTiling.TileSet.UnionEqUniv.exists_mem_mem {t : TileSet ps ιₜ} (h : t.UnionEqUniv) (x : X) :
    ∃ pt ∈ t, x ∈ pt := by sorry
