-- Prove2me | Theorems.hex_cf.hex_2b.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_upper_bound_eight_fifths
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_upper_bound_eight_fifths
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:23:23.038275+00:00
-- url     : https://prove2.me/theorems/cf2b222c-3da2-55da-b033-b0568dfe668e
-- title:
--   A nontrivial cycle has mean valuation at most 8/5
-- statement:
--   Every odd minimum below 33 (3,5,...,31) has a Syracuse trajectory that falls below itself, so a nontrivial cycle minimum is at least 33. Then 99(3x+1) ≤ 300x at every cycle state, and the exact product identity gives 99^p·2^K ≤ 300^p. Raising to the fifth power and assuming 5K > 8p forces 2434534527744^p < 2430000000000^p, impossible. Therefore K/p ≤ 8/5.
-- source:
--   Sharper pointwise bound from the cycle minimum ≥ 33.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- For a nontrivial Syracuse cycle of period p, let K be the sum of `v₂(3x+1)` over its states. Then `5 * K ≤ 8 * p`, improving `8K ≤ 13p`. No minimum below 33 can occur, so every state is at least 33 and `99(3x+1) ≤ 300x`; combine with the exact product identity. -/
theorem syracuse_cycle_valuation_sum_upper_bound_eight_fifths (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    5 * K ≤ 8 * p := by sorry
end CollatzFrontier
