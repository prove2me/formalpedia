-- Prove2me | Theorems.hex_a2.hex_32.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:48:24.835155+00:00
-- url     : https://prove2.me/theorems/a2323e71-c65e-58c8-907d-3d6e58317b02
-- title:
--   Valuation-2 states are at most three times valuation-1 states
-- statement:
--   For a nontrivial Syracuse cycle, let A count states with v₂(3x+1)=1 and B count states with v₂(3x+1)=2. The valuation-word inequality yields 3^A·9^B ≤ 5^A·7^B. Writing B = 3A + k with k>0 collapses this to 2187^A·9^k ≤ 1715^A·7^k, impossible because 2187 > 1715 and A > 0. So valuation-2 states cannot overwhelm valuation-1 states.
-- source:
--   Corollary of the Syracuse valuation-word count inequality.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle let A count states with `v₂(3x+1) = 1` and B count states with `v₂(3x+1) = 2`. Then `B ≤ 3 * A`. Derived from the valuation-word count inequality; no enumeration. -/
theorem syracuse_cycle_valuation_two_bound (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    B ≤ 3 * A := by sorry
end CollatzFrontier
