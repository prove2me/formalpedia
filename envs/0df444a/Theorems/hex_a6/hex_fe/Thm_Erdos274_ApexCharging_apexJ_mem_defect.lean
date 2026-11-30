-- Prove2me | Theorems.hex_a6.hex_fe.Thm_Erdos274_ApexCharging_apexJ_mem_defect
-- name    : Erdos274.ApexCharging.apexJ_mem_defect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:15.179358+00:00
-- url     : https://prove2.me/theorems/a6fe8751-8c7f-5d26-be00-0ecb7a708fed
-- title:
--   Apex Charging: apex J mem defect
-- statement:
--   An exact-7 apex in `U + eᵢ` lies in `𝒟`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L142-L146
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L142-L146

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

theorem Erdos274.ApexCharging.apexJ_mem_defect {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h : ι → ℕ} (hh : h ∈ H₀)
    (hi : h + Pi.single j 1 ∈ shift (Pi.single i t) (up H₀)) :
    h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by sorry
