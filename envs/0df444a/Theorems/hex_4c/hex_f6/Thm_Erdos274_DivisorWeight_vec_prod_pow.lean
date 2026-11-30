-- Prove2me | Theorems.hex_4c.hex_f6.Thm_Erdos274_DivisorWeight_vec_prod_pow
-- name    : Erdos274.DivisorWeight.vec_prod_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:30.594274+00:00
-- url     : https://prove2.me/theorems/4cf67096-efc4-409f-adc0-64b5fa4dee50
-- title:
--   Divisor Weight: vec prod pow
-- statement:
--   The exponent vector of `∏ qᵢ^{aᵢ}` is `a`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L212-L213
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L212-L213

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

theorem Erdos274.DivisorWeight.vec_prod_pow (a : ι → ℕ) : vec q (∏ i, q i ^ a i) = a := by sorry
