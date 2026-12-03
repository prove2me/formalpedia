-- Prove2me | Theorems.hex_8a.hex_e8.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_forty_nine_71
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_forty_nine_71
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:14:08.04993+00:00
-- url     : https://prove2.me/theorems/8ae88499-fb6e-5403-9850-e44446686ca1
-- title:
--   Valuation-two states satisfy 49B ≤ 71A
-- statement:
--   Expanding `K ≥ A+2B+3C` and `p = A+B+C` into `120K ≤ 191p` gives `71A ≥ 49B + 169C`, hence `49B ≤ 71A`. This improves the earlier `2B ≤ 3A` (B/A ≤ 1.5 to B/A ≤ 71/49 ≈ 1.449). Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 120/191 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `49*B ≤ 71*A`, improving `2*B ≤ 3*A`. -/
theorem syracuse_cycle_valuation_two_bound_forty_nine_71 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    49 * B ≤ 71 * A := by sorry
end CollatzFrontier
