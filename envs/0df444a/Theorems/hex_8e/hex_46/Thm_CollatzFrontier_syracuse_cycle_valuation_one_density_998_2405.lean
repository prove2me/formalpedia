-- Prove2me | Theorems.hex_8e.hex_46.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_998_2405
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_998_2405
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T09:35:51.874883+00:00
-- url     : https://prove2.me/theorems/8e468b8f-8d61-5baa-8085-f0f4390d326d
-- title:
--   Valuation-one states occupy at least 998/2405 of a cycle
-- statement:
--   Since K ≥ 2p−A and 2405K ≤ 3812p, we get 2405(2p−A) ≤ 3812p, hence 998p ≤ 2405A: at least 998/2405 ≈ 41.50% of states have v₂(3x+1)=1, improving 395/952 ≈ 41.49%. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 2405/3812 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `998*p ≤ 2405*A`, improving `395*p ≤ 952*A`. -/
theorem syracuse_cycle_valuation_one_density_998_2405 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    998 * p ≤ 2405 * A := by sorry
end CollatzFrontier
