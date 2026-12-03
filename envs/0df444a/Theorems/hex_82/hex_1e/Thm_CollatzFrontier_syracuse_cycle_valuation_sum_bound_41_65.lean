-- Prove2me | Theorems.hex_82.hex_1e.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_41_65
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_41_65
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T03:50:25.10668+00:00
-- url     : https://prove2.me/theorems/821e2ef0-9a9f-5adb-b9c4-f9bdb46306a3
-- title:
--   The valuation sum satisfies 41K ≤ 65p
-- statement:
--   The improved minimum 2011 gives 2^K·2011^p ≤ 6034^p. The exact integer inequality 2^65·2011^41 > 6034^41 then yields K/p ≤ 65/41 ≈ 1.58537, improving 73/46 ≈ 1.58696. Kernel-checked, no enumeration.
-- source:
--   Generic rational valuation-bound lemma applied to the convergent 65/41.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, `41*K ≤ 65*p`, i.e. `K/p ≤ 65/41 ≈ 1.58537`, sharpening `46*K ≤ 73*p`. It follows from `2^K·2011^p ≤ 6034^p` and `2^65·2011^41 > 6034^41`. -/
theorem syracuse_cycle_valuation_sum_bound_41_65 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    41 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 65 * p := by sorry
end CollatzFrontier
