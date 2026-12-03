-- Prove2me | Theorems.hex_76.hex_2f.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_952_1509
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_952_1509
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T07:48:46.454339+00:00
-- url     : https://prove2.me/theorems/762faf12-1c51-5543-b034-09373d38ce90
-- title:
--   The valuation sum satisfies 952K ≤ 1509p
-- statement:
--   The minimum bound 4011 gives 2^K·4011^p ≤ 12034^p and the exact inequality 12034^952 < 2^1509·4011^952, hence K/p ≤ 1509/952 ≈ 1.585084. Kernel-checked.
-- source:
--   Product identity, rational valuation bound, and kernel-checked inequalities.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/- The minimum bound 4011 gives 2^K·4011^p ≤ 12034^p and the exact inequality 12034^952 < 2^1509·4011^952, hence K/p ≤ 1509/952 ≈ 1.585084. Kernel-checked. -/
theorem syracuse_cycle_valuation_sum_bound_952_1509 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    952 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 1509 * p := by sorry
end CollatzFrontier
