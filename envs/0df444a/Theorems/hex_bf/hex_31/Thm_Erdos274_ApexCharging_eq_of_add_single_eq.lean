-- Prove2me | Theorems.hex_bf.hex_31.Thm_Erdos274_ApexCharging_eq_of_add_single_eq
-- name    : Erdos274.ApexCharging.eq_of_add_single_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:24.957525+00:00
-- url     : https://prove2.me/theorems/bf31b50f-c39c-415c-8a56-50fc5d0f6e5f
-- title:
--   Apex Charging: eq of add single eq
-- statement:
--   Two minimal heads that differ by a move along coordinate `i` are equal, and
--   so are the moves.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L222-L244
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L222-L244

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

theorem Erdos274.ApexCharging.eq_of_add_single_eq {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    {h h' : ι → ℕ} (hh : h ∈ H₀) (hh' : h' ∈ H₀) {m m' : ℕ}
    (heq : h + Pi.single i m = h' + Pi.single i m') : h = h' ∧ m = m' := by sorry
