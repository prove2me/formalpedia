-- Prove2me | Theorems.hex_bc.hex_7e.Thm_Erdos274_DivisorWeight_W_fib
-- name    : Erdos274.DivisorWeight.W_fib
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:17.885981+00:00
-- url     : https://prove2.me/theorems/bc7e05ef-d8ef-4dc0-bcbc-d4e146525cc3
-- title:
--   Divisor Weight: W fib
-- statement:
--   The mass of a fibre: `w(b)·∏_{bᵢ = vᵢ} (1 − rᵢ)⁻¹`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L172-L182
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L172-L182

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]

theorem Erdos274.DivisorWeight.W_fib {v b : ι → ℕ} (hb : b ≤ v) (r : ι → ℝ≥0∞) :
    W r (fib v b) = w r b * ∏ i, if b i < v i then 1 else (1 - r i)⁻¹ := by sorry
