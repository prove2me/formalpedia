-- Prove2me | Theorems.hex_d8.hex_2e.Thm_Erdos274_ApexCharging_eq_of_up_antichain_add_eq
-- name    : Erdos274.ApexCharging.eq_of_up_antichain_add_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:17.960509+00:00
-- url     : https://prove2.me/theorems/d82e8273-b23a-55f3-80a4-c5eb2b6a5c7a
-- title:
--   Apex Charging: eq of up antichain add eq
-- statement:
--   An antichain head below `h`, together with a pointwise lower bound on its
--   increment, forces equality in both summands.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L167-L183
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L167-L183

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
variable [DecidableEq ι] {i j : ι} {t : ℕ}
omit [DecidableEq ι]

theorem Erdos274.ApexCharging.eq_of_up_antichain_add_eq {H₀ : Set (ι → ℕ)}
    (hH₀ : IsAntichain (· ≤ ·) H₀) {h hd l e : ι → ℕ}
    (hh : h ∈ H₀) (hhd : hd ∈ up H₀) (hle : e ≤ l) (hpt : hd + l = h + e) :
    hd = h ∧ l = e := by sorry
