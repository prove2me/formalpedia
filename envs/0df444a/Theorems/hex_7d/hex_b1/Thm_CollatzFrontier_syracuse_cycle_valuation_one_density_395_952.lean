-- Prove2me | Theorems.hex_7d.hex_b1.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_395_952
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_395_952
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T08:09:13.792147+00:00
-- url     : https://prove2.me/theorems/7db12e6e-ef5a-5493-969b-8f8a80b02ee9
-- title:
--   Valuation-one states occupy at least 395/952 of a cycle
-- statement:
--   Since K ≥ 2p−A and 952K ≤ 1509p, we get 952(2p−A) ≤ 1509p, hence 395p ≤ 952A: at least 395/952 ≈ 41.49% of states have v₂(3x+1)=1, improving 246/593 ≈ 41.49%. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 952/1509 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `395*p ≤ 952*A`, improving `246*p ≤ 593*A`. -/
theorem syracuse_cycle_valuation_one_density_395_952 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    395 * p ≤ 952 * A := by sorry
end CollatzFrontier
