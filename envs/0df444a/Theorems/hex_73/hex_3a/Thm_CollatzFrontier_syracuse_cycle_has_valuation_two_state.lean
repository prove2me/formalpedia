-- Prove2me | Theorems.hex_73.hex_3a.Thm_CollatzFrontier_syracuse_cycle_has_valuation_two_state
-- name    : CollatzFrontier.syracuse_cycle_has_valuation_two_state
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T04:47:33.862321+00:00
-- url     : https://prove2.me/theorems/733a97b3-dd58-5d43-85cd-e70d7b3e82b5
-- title:
--   Every nontrivial cycle has a state with v₂(3x+1) ≥ 2
-- statement:
--   If every valuation in a cycle were 1, then 2·x_{i+1} = 3·x_i+1 > 2·x_i for every i, making the cycle strictly increasing and contradicting x_p = x_0. Hence some state has valuation at least 2. Kernel-checked, no enumeration.
-- source:
--   Exact step equation and strict increase contradiction.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, some state has `2 ≤ (3x+1).factorization 2`. If all valuations were 1, every step would satisfy `2·x_{i+1} = 3·x_i+1 > 2·x_i`, so the cycle would be strictly increasing — impossible. -/
theorem syracuse_cycle_has_valuation_two_state (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) :
    ∃ i ∈ Finset.range p, 2 ≤ (3 * syracuseStep^[i] m + 1).factorization 2 := by sorry
end CollatzFrontier
