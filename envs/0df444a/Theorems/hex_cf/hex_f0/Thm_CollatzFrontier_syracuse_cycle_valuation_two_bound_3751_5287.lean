-- Prove2me | Theorems.hex_cf.hex_f0.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_3751_5287
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_3751_5287
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T15:00:29.21319+00:00
-- url     : https://prove2.me/theorems/cff04334-23d2-59eb-904f-380a84ee4d34
-- title:
--   Valuation-two states satisfy 3751B ≤ 5287A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 9038K ≤ 14325p gives 5287A ≥ 3751B + 12789C, hence 3751B ≤ 5287A: B/A ≤ 5287/3751 ≈ 1.40949, improving 1363/967 ≈ 1.40951. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 9038/14325 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
set_option maxRecDepth 1000000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `3751*B ≤ 5287*A`, improving `967*B ≤ 1363*A`. -/
theorem syracuse_cycle_valuation_two_bound_3751_5287 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    3751 * B ≤ 5287 * A := by sorry
end CollatzFrontier
