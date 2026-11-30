-- Prove2me | Theorems.hex_cd.hex_a0.Thm_Erdos274_DivisorWeight_mem_fib_prod
-- name    : Erdos274.DivisorWeight.mem_fib_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:34.059836+00:00
-- url     : https://prove2.me/theorems/cda04b1a-3779-4d29-ac6e-21ae38f1f6bf
-- title:
--   Divisor Weight: mem fib prod
-- statement:
--   The Divisor Weight construction uses the mem fib prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L266-L273
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L266-L273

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

theorem Erdos274.DivisorWeight.mem_fib_prod {n : ℕ} (hn : Smooth q n) (z : ι → ℕ) :
    (∏ i, q i ^ min (z i) (vec q n i)) ∈ n.divisors ∧
      z ∈ fib (vec q n) (vec q (∏ i, q i ^ min (z i) (vec q n i))) := by sorry
