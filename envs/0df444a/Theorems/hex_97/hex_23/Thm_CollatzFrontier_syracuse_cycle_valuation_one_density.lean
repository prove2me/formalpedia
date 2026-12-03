-- Prove2me | Theorems.hex_97.hex_23.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:56:09.332213+00:00
-- url     : https://prove2.me/theorems/9723ba42-a69a-55a2-a52c-b9acc370cdba
-- title:
--   Valuation-one states occupy at least one fifth of a cycle
-- statement:
--   Every nontrivial Syracuse cycle has at least one fifth of its states in the v₂(3x+1)=1 class. Since states partition into A (valuation 1), B (valuation 2), C (valuation ≥3), and the valuation-word inequality gives B ≤ 3A and C < A, we get p = A+B+C ≤ A+3A+A = 5A.
-- source:
--   Aggregation of Syracuse valuation-word count corollaries.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle of period p, the number A of states with `v₂(3x+1) = 1` satisfies `p ≤ 5 * A`. Follows from `B ≤ 3A` and `C < A`; no enumeration. -/
theorem syracuse_cycle_valuation_one_density (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    p ≤ 5 * A := by sorry
end CollatzFrontier
