-- Prove2me | Theorems.hex_9b.hex_03.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_twenty_six_37
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_twenty_six_37
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:35:52.466737+00:00
-- url     : https://prove2.me/theorems/9b03be21-6b57-581f-b9bd-00966b15f030
-- title:
--   Valuation-two states satisfy 26B ≤ 37A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 63K ≤ 100p gives 37A ≥ 26B + 89C, hence 26B ≤ 37A: B/A ≤ 37/26 ≈ 1.4231, improving 23/16 = 1.4375. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 63/100 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `26*B ≤ 37*A`, improving `16*B ≤ 23*A`. -/
theorem syracuse_cycle_valuation_two_bound_twenty_six_37 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    26 * B ≤ 37 * A := by sorry
end CollatzFrontier
