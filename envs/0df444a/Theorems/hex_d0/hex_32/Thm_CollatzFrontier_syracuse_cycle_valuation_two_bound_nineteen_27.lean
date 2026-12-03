-- Prove2me | Theorems.hex_d0.hex_32.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_nineteen_27
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_nineteen_27
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:51:11.442752+00:00
-- url     : https://prove2.me/theorems/d032d381-ae50-5ad2-846d-2d115d7d55ca
-- title:
--   Valuation-two states satisfy 19B ≤ 27A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 46K ≤ 73p gives 27A ≥ 19B + 65C, hence 19B ≤ 27A: B/A ≤ 27/19 ≈ 1.4211, improving 37/26 ≈ 1.4231. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 46/73 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `19*B ≤ 27*A`, improving `26*B ≤ 37*A`. -/
theorem syracuse_cycle_valuation_two_bound_nineteen_27 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    19 * B ≤ 27 * A := by sorry
end CollatzFrontier
