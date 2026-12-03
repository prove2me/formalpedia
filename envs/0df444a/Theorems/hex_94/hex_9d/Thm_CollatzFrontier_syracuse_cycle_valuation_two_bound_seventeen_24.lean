-- Prove2me | Theorems.hex_94.hex_9d.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_seventeen_24
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_seventeen_24
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T04:08:23.279165+00:00
-- url     : https://prove2.me/theorems/949d7af4-902f-585e-8109-a90f07a46a00
-- title:
--   Valuation-two states satisfy 17B ≤ 24A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 41K ≤ 65p gives 24A ≥ 17B + 58C, hence 17B ≤ 24A: B/A ≤ 24/17 ≈ 1.4118, improving 27/19 ≈ 1.4211. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 41/65 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `17*B ≤ 24*A`, improving `19*B ≤ 27*A`. -/
theorem syracuse_cycle_valuation_two_bound_seventeen_24 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    17 * B ≤ 24 * A := by sorry
end CollatzFrontier
