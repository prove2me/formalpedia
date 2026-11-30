-- Prove2me | Theorems.hex_a4.hex_78.Thm_Erdos274_DivisorWeight_prod_pow_vec
-- name    : Erdos274.DivisorWeight.prod_pow_vec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:41:45.729095+00:00
-- url     : https://prove2.me/theorems/a478fa24-32af-51e6-b1b3-86b8407604f3
-- title:
--   Divisor Weight: prod pow vec
-- statement:
--   A smooth number is the product of its prime powers.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L216-L228
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L216-L228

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
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi

theorem Erdos274.DivisorWeight.prod_pow_vec {d : ℕ} (hd : Smooth q d) : ∏ i, q i ^ vec q d i = d := by sorry
