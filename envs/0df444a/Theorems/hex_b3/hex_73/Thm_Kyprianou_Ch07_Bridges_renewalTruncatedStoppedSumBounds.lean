-- Prove2me | Theorems.hex_b3.hex_73.Thm_Kyprianou_Ch07_Bridges_renewalTruncatedStoppedSumBounds
-- name    : Kyprianou.Ch07.Bridges.renewalTruncatedStoppedSumBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:54:10.857628+00:00
-- url     : https://prove2.me/theorems/b373a383-17e8-52ce-b2e9-2f4b22631d47
-- title:
--   Truncated renewal stopped sums lie between the capped epoch and twice the level
-- statement:
--   On a nonnegative-spacing path, until the first crossing of the level, the capped stopped sum is the actual renewal epoch. At the crossing, its value is at least the level and at most twice the level; it remains constant thereafter. Induction proves the finite-horizon inequalities and the exact equality before crossing.
-- source:
--   Erickson (1973), The strong law of large numbers when the mean is undefined, Lemma 1 and Corollary 4; Sato (2001), Theorem 5.8.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.renewalTruncatedStoppedSumBounds (z : Nat → Real) (hz : ∀ n, 0≤z n) (t : Real) (ht : 0<t) :
    let S (n : Nat) := ∑ k ∈ Finset.range n, z k
    let C (n : Nat) := ∑ k ∈ Finset.range n, if S k≤t then min (z k) t else 0
    ∀ n : Nat, min (S n) t≤C n ∧ C n≤2*t ∧ (S n≤t → C n=S n) := by
  sorry
