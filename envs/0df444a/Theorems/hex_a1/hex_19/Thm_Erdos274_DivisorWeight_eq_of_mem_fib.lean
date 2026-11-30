-- Prove2me | Theorems.hex_a1.hex_19.Thm_Erdos274_DivisorWeight_eq_of_mem_fib
-- name    : Erdos274.DivisorWeight.eq_of_mem_fib
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:41.741366+00:00
-- url     : https://prove2.me/theorems/a119759c-1484-4bd7-8bf6-13f48fdc28be
-- title:
--   Divisor Weight: eq of mem fib
-- statement:
--   The Divisor Weight construction uses the eq of mem fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L276-L280
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L276-L280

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
omit [Fintype ι]

theorem Erdos274.DivisorWeight.eq_of_mem_fib [Finite ι] {n e e' : ℕ} (hn : Smooth q n) (he : e ∈ n.divisors)
    (he' : e' ∈ n.divisors) {z : ι → ℕ} (hz : z ∈ fib (vec q n) (vec q e))
    (hz' : z ∈ fib (vec q n) (vec q e')) : e = e' := by sorry
