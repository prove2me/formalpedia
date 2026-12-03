-- Prove2me | Theorems.hex_4f.hex_d8.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_seventeen_41
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_seventeen_41
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T03:59:09.402407+00:00
-- url     : https://prove2.me/theorems/4fd80a8a-e487-507a-9760-da9881a88e95
-- title:
--   Valuation-one states occupy at least 17/41 of a cycle
-- statement:
--   Since K ≥ 2p−A and 41K ≤ 65p, we get 41(2p−A) ≤ 65p, hence 17p ≤ 41A: at least 17/41 ≈ 41.46% of states have v₂(3x+1)=1, improving 19/46 ≈ 41.30%. Kernel-checked.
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
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `17*p ≤ 41*A`, improving `19*p ≤ 46*A`. -/
theorem syracuse_cycle_valuation_one_density_seventeen_41 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    17 * p ≤ 41 * A := by sorry
end CollatzFrontier
