-- Prove2me | Theorems.hex_c2.hex_f6.Thm_Front_exists_extend_gt
-- name    : Front.exists_extend_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T18:43:24.000214+00:00
-- url     : https://prove2.me/theorems/c2f6164b-ee41-4fed-941a-de1c732dbb81
-- title:
--   Front: exists extend gt
-- statement:
--   An increasing list contained in `M` can be extended by one further element of `M`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/NashWilliams/Combinatorics/Front/Rank.lean#L194-L198
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/NashWilliams/Combinatorics/Front/Rank.lean#L194-L198

module
public import Definitions.hex_54.hex_4c.Def_LeanPool_NashWilliams_Combinatorics_Front_Defs
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.Order.Lattice.Nat
public import Definitions.hex_c9.hex_40.Def_LeanPool_NashWilliams_Combinatorics_Front_Rank
set_option autoImplicit true
@[expose] public section
public section
open Set List Ordinal
universe u
noncomputable section
open Front
variable {F : Set (List ℕ)} {M : ℕ → ℕ}

theorem Front.exists_extend_gt (hM : StrictMono M) (s : List ℕ) :
    ∃ x ∈ Set.range M, ∀ y ∈ s, y < x := by sorry
