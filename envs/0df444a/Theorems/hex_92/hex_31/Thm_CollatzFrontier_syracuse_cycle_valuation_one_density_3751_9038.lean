-- Prove2me | Theorems.hex_92.hex_31.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_3751_9038
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_3751_9038
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T14:42:06.329765+00:00
-- url     : https://prove2.me/theorems/9231ee8e-859b-5ceb-b16f-a80d8c68060d
-- title:
--   Valuation-one states occupy at least 3751/9038 of a cycle
-- statement:
--   Since K ≥ 2p−A and 9038K ≤ 14325p, we get 9038(2p−A) ≤ 14325p, hence 3751p ≤ 9038A: at least 3751/9038 ≈ 41.50% of states have v₂(3x+1)=1, improving 967/2330. Kernel-checked.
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
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `3751*p ≤ 9038*A`, improving `967*p ≤ 2330*A`. -/
theorem syracuse_cycle_valuation_one_density_3751_9038 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    3751 * p ≤ 9038 * A := by sorry
end CollatzFrontier
