-- Prove2me | Theorems.hex_67.hex_fb.Thm_Erdos274_SevenJoin_not_le_of_meet
-- name    : Erdos274.SevenJoin.not_le_of_meet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:45:02.335803+00:00
-- url     : https://prove2.me/theorems/67fbfd6e-a447-544e-ba3c-8f1aa08dcf4a
-- title:
--   Seven Join: not le of meet
-- statement:
--   Sharing an `F`-coset with a non-universal part forces non-universality.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L96-L114
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L96-L114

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

theorem Erdos274.SevenJoin.not_le_of_meet {j k : κ} (hj : ¬ F ≤ C.parts j) {δ : G ⧸ F}
    (hδj : δ ∈ QuotientShadow.shadow C F j)
    (hδk : δ ∈ QuotientShadow.shadow C F k) : ¬ F ≤ C.parts k := by sorry
