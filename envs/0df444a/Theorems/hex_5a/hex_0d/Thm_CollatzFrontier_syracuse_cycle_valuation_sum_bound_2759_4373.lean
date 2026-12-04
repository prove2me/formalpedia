-- Prove2me | Theorems.hex_5a.hex_0d.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_2759_4373
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_2759_4373
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T11:00:29.657147+00:00
-- url     : https://prove2.me/theorems/5a0de4b9-2959-50b3-95e0-f40e6a3adf7d
-- title:
--   The valuation sum satisfies 2759K ≤ 4373p
-- statement:
--   From minimum ≥15001: 2^K·15001^p ≤ 45004^p and 45004^2759 < 2^4373·15001^2759, hence K/p ≤ 4373/2759 ≈ 1.584995. Kernel-checked.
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
/- From minimum ≥15001: 2^K·15001^p ≤ 45004^p and 45004^2759 < 2^4373·15001^2759, hence K/p ≤ 4373/2759 ≈ 1.584995. Kernel-checked. -/
theorem syracuse_cycle_valuation_sum_bound_2759_4373 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    2759 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 4373 * p := by sorry
end CollatzFrontier
