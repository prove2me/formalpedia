-- Prove2me | Theorems.hex_a1.hex_ac.Thm_Erdos274_ApexCharging_mem_shift_up
-- name    : Erdos274.ApexCharging.mem_shift_up
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:54:52.820283+00:00
-- url     : https://prove2.me/theorems/a1ac56f7-a79a-41a4-a749-a552e8a83271
-- title:
--   Apex Charging: mem shift up
-- statement:
--   The Apex Charging construction uses the mem shift up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L87-L101
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L87-L101

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}

theorem Erdos274.ApexCharging.mem_shift_up {e z : ι → ℕ} {H : Set (ι → ℕ)} :
    z ∈ shift e (up H) ↔ ∃ h ∈ H, h + e ≤ z := by sorry
