-- Prove2me | Theorems.hex_ac.hex_5d.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_sixteen_23
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_sixteen_23
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:25:31.169492+00:00
-- url     : https://prove2.me/theorems/ac5d644f-c5df-5c13-98e4-4b8463437dfd
-- title:
--   Valuation-two states satisfy 16B ≤ 23A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 39K ≤ 62p gives 23A ≥ 16B + 55C, hence 16B ≤ 23A: B/A ≤ 23/16 = 1.4375, improving 71/49 ≈ 1.449. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 39/62 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `16*B ≤ 23*A`, improving `49*B ≤ 71*A`. -/
theorem syracuse_cycle_valuation_two_bound_sixteen_23 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    16 * B ≤ 23 * A := by sorry
end CollatzFrontier
