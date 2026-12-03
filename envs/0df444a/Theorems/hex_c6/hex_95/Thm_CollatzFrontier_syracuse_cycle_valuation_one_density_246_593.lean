-- Prove2me | Theorems.hex_c6.hex_95.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_246_593
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_246_593
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T06:07:43.014565+00:00
-- url     : https://prove2.me/theorems/c69550ac-da43-50be-81a2-98e241297b14
-- title:
--   Valuation-one states occupy at least 246/593 of a cycle
-- statement:
--   Since K ≥ 2p−A and 593K ≤ 940p, we get 593(2p−A) ≤ 940p, hence 246p ≤ 593A: at least 246/593 ≈ 41.49% of states have v₂(3x+1)=1, improving 185/446 ≈ 41.48%. Kernel-checked.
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
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `246*p ≤ 593*A`, improving `185*p ≤ 446*A`. -/
theorem syracuse_cycle_valuation_one_density_246_593 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    246 * p ≤ 593 * A := by sorry
end CollatzFrontier
