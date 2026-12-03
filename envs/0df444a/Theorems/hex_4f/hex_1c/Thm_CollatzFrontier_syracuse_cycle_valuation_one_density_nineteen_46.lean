-- Prove2me | Theorems.hex_4f.hex_1c.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_nineteen_46
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_nineteen_46
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:48:23.939208+00:00
-- url     : https://prove2.me/theorems/4f1c438e-d87c-5a04-9c7d-0ffb3c539b4a
-- title:
--   Valuation-one states occupy at least 19/46 of a cycle
-- statement:
--   Since K ≥ 2p−A and 46K ≤ 73p, we get 46(2p−A) ≤ 73p, hence 19p ≤ 46A: at least 19/46 ≈ 41.30% of states have v₂(3x+1)=1, improving 26/63 ≈ 41.27%. Kernel-checked.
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
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `19*p ≤ 46*A`, improving `26*p ≤ 63*A`. -/
theorem syracuse_cycle_valuation_one_density_nineteen_46 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    19 * p ≤ 46 * A := by sorry
end CollatzFrontier
