-- Prove2me | Theorems.hex_b2.hex_1d.Thm_Erdos274_DivisorWeight_factorization_prod_pow_apply
-- name    : Erdos274.DivisorWeight.factorization_prod_pow_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:31.067421+00:00
-- url     : https://prove2.me/theorems/b21d0fa9-889f-50c8-996f-70331d2f5945
-- title:
--   Divisor Weight: factorization prod pow apply
-- statement:
--   The Divisor Weight construction uses the factorization prod pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L205-L209
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L205-L209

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

theorem Erdos274.DivisorWeight.factorization_prod_pow_apply (a : ι → ℕ) (j : ι) :
    (∏ i, q i ^ a i).factorization (q j) = a j := by sorry
