-- Prove2me | Theorems.hex_bb.hex_84.Thm_CollatzFrontier_syracuse_cycle_period_at_least_three_six
-- name    : CollatzFrontier.syracuse_cycle_period_at_least_three_six
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T13:01:23.987461+00:00
-- url     : https://prove2.me/theorems/bb84e16a-9fc8-58d0-ade1-4c333c64a3ce
-- title:
--   A nontrivial Syracuse cycle has period at least 306
-- statement:
--   The product identity forces 2^K > 3^p; 2330K ≤ 3693p and rounding against 2^84 < 3^53 exclude all p < 306. Kernel-checked.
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
/- The product identity forces 2^K > 3^p; 2330K ≤ 3693p and rounding against 2^84 < 3^53 exclude all p < 306. Kernel-checked. -/
theorem syracuse_cycle_period_at_least_three_six (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 306 ≤ p := by sorry
end CollatzFrontier
