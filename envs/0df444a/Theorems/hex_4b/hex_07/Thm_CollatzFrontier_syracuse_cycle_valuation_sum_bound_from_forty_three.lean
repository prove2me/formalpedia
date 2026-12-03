-- Prove2me | Theorems.hex_4b.hex_07.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_from_forty_three
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_from_forty_three
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:05:00.308525+00:00
-- url     : https://prove2.me/theorems/4b071c60-4c53-5c6b-b1bc-78194c76cf5f
-- title:
--   The valuation sum is bounded by (3 + 1/43)^p
-- statement:
--   Since the minimum of a nontrivial Syracuse cycle is at least 43, every state x satisfies 43(3x+1) ≤ 130x. Multiplying over the period and using the exact product identity gives 2^K·43^p ≤ 130^p, i.e. 2^{K/p} ≤ 3 + 1/43.
-- source:
--   Numeric instance of the sharp minimum-controlled bound with the ≥43 minimum.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle every state is at least 43, so `43(3x+1) ≤ 130x`; with the product identity this gives `2^K · 43^p ≤ 130^p`, i.e. `2^{K/p} ≤ 3 + 1/43`. -/
theorem syracuse_cycle_valuation_sum_bound_from_forty_three (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * 43 ^ p ≤ 130 ^ p := by sorry
end CollatzFrontier
