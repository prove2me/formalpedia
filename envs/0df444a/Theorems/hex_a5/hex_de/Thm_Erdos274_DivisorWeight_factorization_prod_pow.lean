-- Prove2me | Theorems.hex_a5.hex_de.Thm_Erdos274_DivisorWeight_factorization_prod_pow
-- name    : Erdos274.DivisorWeight.factorization_prod_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:33.232193+00:00
-- url     : https://prove2.me/theorems/a5decd35-be3d-4ca0-acf2-f19364473f65
-- title:
--   Divisor Weight: factorization prod pow
-- statement:
--   The Divisor Weight construction uses the factorization prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L194-L197
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L194-L197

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

theorem Erdos274.DivisorWeight.factorization_prod_pow (a : ι → ℕ) :
    (∏ i, q i ^ a i).factorization = ∑ i, Finsupp.single (q i) (a i) := by sorry
