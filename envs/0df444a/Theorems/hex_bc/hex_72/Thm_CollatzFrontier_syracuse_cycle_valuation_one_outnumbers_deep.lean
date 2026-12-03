-- Prove2me | Theorems.hex_bc.hex_72.Thm_CollatzFrontier_syracuse_cycle_valuation_one_outnumbers_deep
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_outnumbers_deep
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:45:02.536872+00:00
-- url     : https://prove2.me/theorems/bc72065d-206b-54d1-a4d9-d31862919a30
-- title:
--   Valuation-one states strictly outnumber deep states in a cycle
-- statement:
--   For a nontrivial Syracuse cycle, let A be the number of states with v₂(3x+1)=1 and C the number with v₂(3x+1)≥3. The valuation-word inequality forces C < A: writing C = A + k, the inequality collapses to 3^A·5^k ≤ 2^A·2^k, impossible since 3^A > 2^A and 5^k ≥ 2^k when A > 0. Thus deep 5 mod 8 states can never be the majority.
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
/-- In a nontrivial Syracuse cycle let A count states with `v₂(3x+1) = 1` and C count states with `v₂(3x+1) ≥ 3`. Then `C < A`. Derived from the valuation-word count inequality; no enumeration. -/
theorem syracuse_cycle_valuation_one_outnumbers_deep (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    C < A := by sorry
end CollatzFrontier
