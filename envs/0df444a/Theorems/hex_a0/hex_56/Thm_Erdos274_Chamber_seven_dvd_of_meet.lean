-- Prove2me | Theorems.hex_a0.hex_56.Thm_Erdos274_Chamber_seven_dvd_of_meet
-- name    : Erdos274.Chamber.seven_dvd_of_meet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:21.736384+00:00
-- url     : https://prove2.me/theorems/a0561da8-5e1b-475f-9004-0f97419da56d
-- title:
--   Chamber: seven dvd of meet
-- statement:
--   **The 7-chamber lemma.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L174-L176
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L174-L176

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

theorem Erdos274.Chamber.seven_dvd_of_meet {j k : κ} {δ : G ⧸ F} (hj : loc C F j = 7)
    (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) : 7 ∣ loc C F k := by sorry
