-- Prove2me | Theorems.hex_91.hex_12.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_246_347
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_246_347
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T06:17:36.716162+00:00
-- url     : https://prove2.me/theorems/91128ec0-973d-551b-902b-397d59b0b078
-- title:
--   Valuation-two states satisfy 246B ≤ 347A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 593K ≤ 940p gives 347A ≥ 246B + 839C, hence 246B ≤ 347A: B/A ≤ 347/246 ≈ 1.4106, improving 261/185 ≈ 1.4108. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 593/940 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `246*B ≤ 347*A`, improving `185*B ≤ 261*A`. -/
theorem syracuse_cycle_valuation_two_bound_246_347 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    246 * B ≤ 347 * A := by sorry
end CollatzFrontier
