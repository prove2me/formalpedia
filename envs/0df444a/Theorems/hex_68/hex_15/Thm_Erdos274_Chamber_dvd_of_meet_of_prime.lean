-- Prove2me | Theorems.hex_68.hex_15.Thm_Erdos274_Chamber_dvd_of_meet_of_prime
-- name    : Erdos274.Chamber.dvd_of_meet_of_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:48.482187+00:00
-- url     : https://prove2.me/theorems/68156273-8bda-5375-b110-ae64c7e3a910
-- title:
--   Chamber: dvd of meet of prime
-- statement:
--   A part sharing an `F`-coset with a part of prime local index `p` has
--   `p ∣ ℓ`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L128-L135
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L128-L135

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

theorem Erdos274.Chamber.dvd_of_meet_of_prime {j k : κ} {δ : G ⧸ F} {p : ℕ} (hp : p.Prime)
    (hj : loc C F j = p) (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) :
    p ∣ loc C F k := by sorry
