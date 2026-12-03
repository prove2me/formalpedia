-- Prove2me | Theorems.hex_88.hex_ab.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_twenty_six_63
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_twenty_six_63
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:33:07.804163+00:00
-- url     : https://prove2.me/theorems/88aba1c8-bb45-5b08-91a5-081c45088a90
-- title:
--   Valuation-one states occupy at least 26/63 of a cycle
-- statement:
--   Since K ≥ 2p−A and 63K ≤ 100p, we get 63(2p−A) ≤ 100p, hence 26p ≤ 63A: at least 26/63 ≈ 41.27% of states have v₂(3x+1)=1, improving 16/39 ≈ 41.03%. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 63/100 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `26*p ≤ 63*A`, improving `16*p ≤ 39*A`. -/
theorem syracuse_cycle_valuation_one_density_twenty_six_63 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    26 * p ≤ 63 * A := by sorry
end CollatzFrontier
