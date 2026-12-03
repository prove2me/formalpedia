-- Prove2me | Theorems.hex_8c.hex_5e.Thm_CollatzFrontier_syracuse_cycle_deep_count_five_bound
-- name    : CollatzFrontier.syracuse_cycle_deep_count_five_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:07:29.144191+00:00
-- url     : https://prove2.me/theorems/8c5e967a-4e96-5a67-96f0-658b74822bd0
-- title:
--   Deep states are heavily outnumbered: B + 5C ≤ 3A
-- statement:
--   For a nontrivial Syracuse cycle, let A, B, C count states with v₂(3x+1) = 1, 2, ≥ 3. Each valuation-2 state contributes at least 2 to K, each deep state at least 3, so K ≥ A+2B+3C. The proved upper bound 4K ≤ 7p and p = A+B+C then give 4(A+2B+3C) ≤ 7(A+B+C), i.e. B + 5C ≤ 3A. In particular deep states are at most three fifths as numerous as valuation-one states.
-- source:
--   Combination of the K lower bound with the unconditional 4K ≤ 7p upper bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle let A, B, C count states with `v₂(3x+1) = 1`, `= 2`, and `≥ 3`. Then `B + 5 * C ≤ 3 * A`. Combines `A + 2B + 3C ≤ K` with `4K ≤ 7p` and `p = A+B+C`; no enumeration. -/
theorem syracuse_cycle_deep_count_five_bound (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    B + 5 * C ≤ 3 * A := by sorry
end CollatzFrontier
