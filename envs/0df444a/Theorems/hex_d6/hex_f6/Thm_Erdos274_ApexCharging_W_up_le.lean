-- Prove2me | Theorems.hex_d6.hex_f6.Thm_Erdos274_ApexCharging_W_up_le
-- name    : Erdos274.ApexCharging.W_up_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:37:00.546395+00:00
-- url     : https://prove2.me/theorems/d6f60580-6cac-5ec0-8c5e-d0553a2f6ebd
-- title:
--   Apex Charging: W up le
-- statement:
--   The up-set analogue of the finite union bound for a family of principal
--   upper sets.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L61-L78
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L61-L78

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

theorem Erdos274.ApexCharging.W_up_le [Fintype ι] {r : ι → ℝ≥0∞} (H₀ A : Finset (ι → ℕ)) :
    W r (up (H₀ : Set (ι → ℕ))) ≤ W r (up (A : Set (ι → ℕ))) +
      W r univ * ∑ h ∈ H₀ \ A, w r h := by sorry
