-- Prove2me | Theorems.hex_55.hex_1b.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_1145_2759
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_1145_2759
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T11:19:48.8865+00:00
-- url     : https://prove2.me/theorems/551b0898-a56d-5c86-89b4-7e84d8fef328
-- title:
--   Valuation-one states occupy at least 1145/2759 of a cycle
-- statement:
--   Since K ≥ 2p−A and 2759K ≤ 4373p, we get 2759(2p−A) ≤ 4373p, hence 1145p ≤ 2759A: at least 1145/2759 ≈ 41.50% of states have v₂(3x+1)=1, improving 998/2405 ≈ 41.50%. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 2759/4373 bound.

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
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `1145*p ≤ 2759*A`, improving `998*p ≤ 2405*A`. -/
theorem syracuse_cycle_valuation_one_density_1145_2759 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    1145 * p ≤ 2759 * A := by sorry
end CollatzFrontier
