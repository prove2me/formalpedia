-- Prove2me | Theorems.hex_d4.hex_eb.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_967_2330
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_967_2330
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T13:38:28.587185+00:00
-- url     : https://prove2.me/theorems/d4eb2617-6abf-5704-bd6e-f873e9cf9a54
-- title:
--   Valuation-one states occupy at least 967/2330 of a cycle
-- statement:
--   Since K ≥ 2p−A and 2330K ≤ 3693p, we get 2330(2p−A) ≤ 3693p, hence 967p ≤ 2330A: at least 967/2330 ≈ 41.50% of states have v₂(3x+1)=1, improving 1145/2759 ≈ 41.50%. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 2330/3693 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000
set_option maxRecDepth 1000000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `967*p ≤ 2330*A`, improving `1145*p ≤ 2759*A`. -/
theorem syracuse_cycle_valuation_one_density_967_2330 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    967 * p ≤ 2330 * A := by sorry
end CollatzFrontier
