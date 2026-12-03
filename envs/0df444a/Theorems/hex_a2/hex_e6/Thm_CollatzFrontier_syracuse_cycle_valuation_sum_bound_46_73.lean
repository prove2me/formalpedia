-- Prove2me | Theorems.hex_a2.hex_e6.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_46_73
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_46_73
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:45:49.922685+00:00
-- url     : https://prove2.me/theorems/a2e67ad4-bed3-59fc-9d00-d9fffb73c90b
-- title:
--   The valuation sum satisfies 46K ≤ 73p
-- statement:
--   The improved minimum 267 gives 2^K·267^p ≤ 802^p. The exact integer inequality 2^73·267^46 > 802^46 then yields K/p ≤ 73/46 ≈ 1.58696, improving 100/63 ≈ 1.58730. Kernel-checked, no enumeration.
-- source:
--   Generic rational valuation-bound lemma applied to the convergent 73/46.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, `46*K ≤ 73*p`, i.e. `K/p ≤ 73/46 ≈ 1.58696`, sharpening `63*K ≤ 100*p`. It follows from `2^K·267^p ≤ 802^p` and `2^73·267^46 > 802^46`. -/
theorem syracuse_cycle_valuation_sum_bound_46_73 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    46 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 73 * p := by sorry
end CollatzFrontier
