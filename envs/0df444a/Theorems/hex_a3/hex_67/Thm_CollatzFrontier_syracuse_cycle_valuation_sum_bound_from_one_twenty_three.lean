-- Prove2me | Theorems.hex_a3.hex_67.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_from_one_twenty_three
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_from_one_twenty_three
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:56:43.500402+00:00
-- url     : https://prove2.me/theorems/a3679236-d7fd-5d04-9248-1972cea81b14
-- title:
--   The valuation sum is bounded by (3 + 1/123)^p
-- statement:
--   Since the minimum of a nontrivial Syracuse cycle is at least 123, every state x satisfies 123(3x+1) ≤ 370x. Multiplying over the period and using the exact product identity gives 2^K·123^p ≤ 370^p, i.e. 2^{K/p} ≤ 3 + 1/123.
-- source:
--   Numeric instance of the sharp minimum-controlled bound with the ≥123 minimum.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle every state is at least 123, so `123(3x+1) ≤ 370x`; with the product identity this gives `2^K · 123^p ≤ 370^p`, i.e. `2^{K/p} ≤ 3 + 1/123`. -/
theorem syracuse_cycle_valuation_sum_bound_from_one_twenty_three (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * 123 ^ p ≤ 370 ^ p := by sorry
end CollatzFrontier
