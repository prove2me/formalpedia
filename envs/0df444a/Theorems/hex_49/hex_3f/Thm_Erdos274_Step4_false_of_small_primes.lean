-- Prove2me | Theorems.hex_49.hex_3f.Thm_Erdos274_Step4_false_of_small_primes
-- name    : Erdos274.Step4.false_of_small_primes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:37.84509+00:00
-- url     : https://prove2.me/theorems/493facaa-7819-571a-a67b-c683b3fb4696
-- title:
--   Step4: false of small primes
-- statement:
--   The Step4 construction uses the false of small primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SmallPrimes.lean#L125-L280
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SmallPrimes.lean#L125-L280

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Lean.Elab.Tactic.Omega
public import Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]

theorem Erdos274.Step4.false_of_small_primes [Finite G] (C : Group.ExactCovering G κ)
    (hκ : 1 < Fintype.card κ) (hinj : Function.Injective fun i ↦ (C.parts i).index)
    (hno2 : ∀ i, (C.parts i).index ≠ 2) (h3 : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ 3) :
    False := by sorry
