-- Prove2me | Theorems.hex_52.hex_67.Thm_Erdos274_ApexCharging_block_mem_defect
-- name    : Erdos274.ApexCharging.block_mem_defect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:26.587109+00:00
-- url     : https://prove2.me/theorems/52671032-1041-5b26-b913-3bf93bccb699
-- title:
--   Apex Charging: block mem defect
-- statement:
--   **The block of an exact-7 apex lies in `𝒟`.**  If `h + eⱼ ∈ 𝒟` then so is
--   `h + eⱼ + m·δᵢ` for every `m < t`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L248-L272
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L248-L272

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

theorem Erdos274.ApexCharging.block_mem_defect {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) {h : ι → ℕ} (hh : h ∈ H₀)
    (hD : h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1))
    {m : ℕ} (hm : m < t) :
    h + Pi.single j 1 + Pi.single i m ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by sorry
