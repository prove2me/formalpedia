-- Prove2me | Theorems.hex_93.hex_b0.Thm_Erdos274_Step4Structure_le_of_isPGroup_of_not_dvd_index
-- name    : Erdos274.Step4Structure.le_of_isPGroup_of_not_dvd_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:29.564514+00:00
-- url     : https://prove2.me/theorems/93b01fd0-8a8a-4c18-9d1b-509d1f844230
-- title:
--   Step4 Structure: le of is PGroup of not dvd index
-- statement:
--   **A `p`-subgroup lies in every normal subgroup of `p′`-index.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Structure.lean#L44-L54
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Structure.lean#L44-L54

module
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Mathlib.GroupTheory.Sylow
public import Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Structure
open CyclotomicBlock
universe u
variable {G : Type u} [Group G] [Finite G]

theorem Erdos274.Step4Structure.le_of_isPGroup_of_not_dvd_index {p : ℕ} [hp : Fact p.Prime] {T N : Subgroup G}
    [N.Normal] (hT : IsPGroup p T) (hN : ¬ p ∣ N.index) : T ≤ N := by sorry
