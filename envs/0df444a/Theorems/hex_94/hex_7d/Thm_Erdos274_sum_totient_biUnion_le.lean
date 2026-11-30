-- Prove2me | Theorems.hex_94.hex_7d.Thm_Erdos274_sum_totient_biUnion_le
-- name    : Erdos274.sum_totient_biUnion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:09.899644+00:00
-- url     : https://prove2.me/theorems/947da9eb-70ec-41b5-9026-a82172239562
-- title:
--   Erdos274: sum totient bi Union le
-- statement:
--   Regrouping a totient sum over divisors by `p`-free parts: with `p ∤ m j`,
--   the totient sum over all divisors of the numbers `m j * p ^ a j` is at most
--   the totient sum over divisors `d'` of the `m j`, each weighted by `p ^ A(d')`
--   where `A(d')` is the largest `a j` among indices with `d' ∣ m j`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L392-L462
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L392-L462

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
variable {κ : Type*} [Fintype κ]

theorem Erdos274.sum_totient_biUnion_le {p : ℕ} (hp : p.Prime) (m a : κ → ℕ)
    (hm : ∀ j, ¬ p ∣ m j) (hm0 : ∀ j, 0 < m j) :
    ∑ d ∈ univ.biUnion fun j ↦ (m j * p ^ a j).divisors, d.totient ≤
      ∑ d' ∈ univ.biUnion fun j ↦ (m j).divisors,
        d'.totient * p ^ ((univ.filter fun j ↦ d' ∣ m j).sup a) := by sorry
