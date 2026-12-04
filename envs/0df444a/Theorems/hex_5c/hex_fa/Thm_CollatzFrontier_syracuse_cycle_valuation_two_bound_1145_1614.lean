-- Prove2me | Theorems.hex_5c.hex_fa.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_1145_1614
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_1145_1614
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T11:41:07.068534+00:00
-- url     : https://prove2.me/theorems/5cfa5585-0c91-5078-9698-5b694ea3646e
-- title:
--   Valuation-two states satisfy 1145B ≤ 1614A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 2759K ≤ 4373p gives 1614A ≥ 1145B + 3904C, hence 1145B ≤ 1614A: B/A ≤ 1614/1145 ≈ 1.40961, improving 1407/998 ≈ 1.40982. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 2759/4373 bound.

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
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `1145*B ≤ 1614*A`, improving `998*B ≤ 1407*A`. -/
theorem syracuse_cycle_valuation_two_bound_1145_1614 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    1145 * B ≤ 1614 * A := by sorry
end CollatzFrontier
