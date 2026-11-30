-- Prove2me | Theorems.hex_c7.hex_74.Thm_Erdos274_ExactEight_dvd_of_meet_of_succ
-- name    : Erdos274.ExactEight.dvd_of_meet_of_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:47.496881+00:00
-- url     : https://prove2.me/theorems/c7741aab-0016-43c4-8a79-b65780efb1d2
-- title:
--   Exact Eight: dvd of meet of succ
-- statement:
--   **The exact-`(p+1)` chamber.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExactEight.lean#L160-L205
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExactEight.lean#L160-L205

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExactEight
open MulAction QuotientShadow SevenJoin Chamber CyclotomicBlock
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)

theorem Erdos274.ExactEight.dvd_of_meet_of_succ {p : ℕ} [Fact p.Prime] (hres : IsPResidual p F) {j k : κ}
    {δ : G ⧸ F} (hj : loc C F j = p + 1) (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) :
    p ∣ loc C F k ∨ (p + 1) ∣ loc C F k := by sorry
