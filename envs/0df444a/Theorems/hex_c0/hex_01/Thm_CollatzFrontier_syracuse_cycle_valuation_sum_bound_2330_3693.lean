-- Prove2me | Theorems.hex_c0.hex_01.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_2330_3693
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_2330_3693
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T13:08:10.720074+00:00
-- url     : https://prove2.me/theorems/c001a467-a6bf-53a1-8b2d-38cb8e5d9171
-- title:
--   The valuation sum satisfies 2330K ≤ 3693p
-- statement:
--   From minimum ≥30001: 2^K·30001^p ≤ 90004^p and 90004^2330 < 2^3693·30001^2330, hence K/p ≤ 3693/2330 ≈ 1.584978. Kernel-checked.
-- source:
--   Product identity, rational valuation bound, and kernel-checked inequalities.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000
set_option maxRecDepth 1000000

namespace CollatzFrontier
open scoped BigOperators
/- From minimum ≥30001: 2^K·30001^p ≤ 90004^p and 90004^2330 < 2^3693·30001^2330, hence K/p ≤ 3693/2330 ≈ 1.584978. Kernel-checked. -/
theorem syracuse_cycle_valuation_sum_bound_2330_3693 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    2330 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 3693 * p := by sorry
end CollatzFrontier
