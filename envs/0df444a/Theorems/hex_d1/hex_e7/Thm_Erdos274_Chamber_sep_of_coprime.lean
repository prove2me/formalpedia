-- Prove2me | Theorems.hex_d1.hex_e7.Thm_Erdos274_Chamber_sep_of_coprime
-- name    : Erdos274.Chamber.sep_of_coprime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:58.273945+00:00
-- url     : https://prove2.me/theorems/d1e7af2f-120e-584c-9d8a-5156204596fc
-- title:
--   Chamber: sep of coprime
-- statement:
--   **Separation**: exact-7 and exact-8 parts share no `F`-coset.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L160-L171
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L160-L171

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)

theorem Erdos274.Chamber.sep_of_coprime {j k : κ} (hj : loc C F j = 7)
    (hk : loc C F k = 2 ^ orderOf (2 : ZMod 7)) :
    Disjoint (shadow C F j) (shadow C F k) := by sorry
