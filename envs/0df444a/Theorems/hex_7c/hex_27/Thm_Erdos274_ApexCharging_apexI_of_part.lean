-- Prove2me | Theorems.hex_7c.hex_27.Thm_Erdos274_ApexCharging_apexI_of_part
-- name    : Erdos274.ApexCharging.apexI_of_part
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:22.068612+00:00
-- url     : https://prove2.me/theorems/7c27b9d1-3de0-53aa-afcc-594f06ca5d59
-- title:
--   Apex Charging: apex I of part
-- statement:
--   **An exact-8 apex is used only by the exact part at its head, or lies in
--   `𝒟`.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L201-L210
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L201-L210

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

theorem Erdos274.ApexCharging.apexI_of_part {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h hd l : ι → ℕ} (hh : h ∈ H₀) (hhd : hd ∈ up H₀)
    (hl : Pi.single j 1 ≤ l ∨ Pi.single i t ≤ l) (hpt : hd + l = h + Pi.single i t) :
    (hd = h ∧ l = Pi.single i t) ∨
      h + Pi.single i t ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by sorry
