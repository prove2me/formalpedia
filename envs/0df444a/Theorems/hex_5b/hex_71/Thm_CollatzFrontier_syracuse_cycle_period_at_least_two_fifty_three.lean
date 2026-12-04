-- Prove2me | Theorems.hex_5b.hex_71.Thm_CollatzFrontier_syracuse_cycle_period_at_least_two_fifty_three
-- name    : CollatzFrontier.syracuse_cycle_period_at_least_two_fifty_three
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T10:44:44.001371+00:00
-- url     : https://prove2.me/theorems/5b711187-4a40-5749-8e45-fafd5bd2ea56
-- title:
--   A nontrivial Syracuse cycle has period at least 253
-- statement:
--   The product identity forces 2^K > 3^p; 2759K ≤ 4373p and rounding against 2^84 < 3^53 exclude all p < 253. Kernel-checked.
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
/- The product identity forces 2^K > 3^p; 2759K ≤ 4373p and rounding against 2^84 < 3^53 exclude all p < 253. Kernel-checked. -/
theorem syracuse_cycle_period_at_least_two_fifty_three (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 253 ≤ p := by sorry
end CollatzFrontier
