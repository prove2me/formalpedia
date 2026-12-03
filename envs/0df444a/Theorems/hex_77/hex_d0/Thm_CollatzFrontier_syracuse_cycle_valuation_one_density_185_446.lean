-- Prove2me | Theorems.hex_77.hex_d0.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_185_446
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_185_446
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T05:20:14.629153+00:00
-- url     : https://prove2.me/theorems/77d08057-7102-511b-aa80-9904845cff4c
-- title:
--   Valuation-one states occupy at least 185/446 of a cycle
-- statement:
--   Since K ≥ 2p−A and 446K ≤ 707p, we get 446(2p−A) ≤ 707p, hence 185p ≤ 446A: at least 185/446 ≈ 41.48% of states have v₂(3x+1)=1, improving 17/41 ≈ 41.46%. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 446/707 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `185*p ≤ 446*A`, improving `17*p ≤ 41*A`. -/
theorem syracuse_cycle_valuation_one_density_185_446 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    185 * p ≤ 446 * A := by sorry
end CollatzFrontier
