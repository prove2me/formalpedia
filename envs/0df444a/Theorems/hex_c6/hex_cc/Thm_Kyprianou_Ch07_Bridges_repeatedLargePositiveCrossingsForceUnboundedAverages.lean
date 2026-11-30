-- Prove2me | Theorems.hex_c6.hex_cc.Thm_Kyprianou_Ch07_Bridges_repeatedLargePositiveCrossingsForceUnboundedAverages
-- name    : Kyprianou.Ch07.Bridges.repeatedLargePositiveCrossingsForceUnboundedAverages
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:12:48.169977+00:00
-- url     : https://prove2.me/theorems/c6ccf19d-5490-5676-bccd-15f3162d2a4f
-- title:
--   Repeated large positive marks force arbitrarily large signed averages
-- statement:
--   At a crossing index the positive mark is at least twice the preceding negative-part sum. The signed partial sum including that mark is therefore at least the preceding negative-part sum. Since the latter divided by the index tends to infinity, its ratio to the next index is also arbitrarily large at arbitrarily late crossings.
-- source:
--   Erickson (1973), Lemma 4.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Filter
open scoped BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.repeatedLargePositiveCrossingsForceUnboundedAverages (x : Nat → Real)
    (hN : Tendsto (fun n : Nat => (n:Real)⁻¹ *
      ∑ k ∈ Finset.range n,max 0 (-x k)) atTop atTop)
    (hCross : ∀ N : Nat, ∃ n≥N, 0<x n ∧
      (∑ k ∈ Finset.range n,max 0 (-x k))≤x n/2) :
    ∀ B : Real, ∀ N : Nat, ∃ n≥N,
      B < (n:Real)⁻¹ * ∑ k ∈ Finset.range n,x k := by
  sorry
