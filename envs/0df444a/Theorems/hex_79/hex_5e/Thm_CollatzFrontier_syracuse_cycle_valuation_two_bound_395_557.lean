-- Prove2me | Theorems.hex_79.hex_5e.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_395_557
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_395_557
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T08:25:22.79361+00:00
-- url     : https://prove2.me/theorems/795eb6a1-18be-5038-98ee-dde53235836e
-- title:
--   Valuation-two states satisfy 395B ≤ 557A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 952K ≤ 1509p gives 557A ≥ 395B + 1347C, hence 395B ≤ 557A: B/A ≤ 557/395 ≈ 1.4101, improving 347/246 ≈ 1.4106. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 952/1509 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `395*B ≤ 557*A`, improving `246*B ≤ 347*A`. -/
theorem syracuse_cycle_valuation_two_bound_395_557 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    395 * B ≤ 557 * A := by sorry
end CollatzFrontier
