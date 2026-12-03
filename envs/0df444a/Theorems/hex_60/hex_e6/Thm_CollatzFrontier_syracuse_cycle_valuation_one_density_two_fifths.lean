-- Prove2me | Theorems.hex_60.hex_e6.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_two_fifths
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_two_fifths
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:25:36.364158+00:00
-- url     : https://prove2.me/theorems/60e64f40-f2a2-5b13-bf0e-5e4d7a2ec976
-- title:
--   Valuation-one states occupy at least two fifths of a cycle
-- statement:
--   Every nontrivial Syracuse cycle has at least 2/5 of its states with v₂(3x+1)=1, improving the earlier 3/8 bound. From K ≥ A+2B+3C and 5K ≤ 8p we get 2B+7C ≤ 3A; with p=A+B+C this yields 2p ≤ 5A.
-- source:
--   Density corollary of the improved valuation-sum upper bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle of period p, the number A of states with `v₂(3x+1) = 1` satisfies `2 * p ≤ 5 * A`, improving `3p ≤ 8A`. From `A + 2B + 3C ≤ K`, `5K ≤ 8p` and `p = A+B+C`; no enumeration. -/
theorem syracuse_cycle_valuation_one_density_two_fifths (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    2 * p ≤ 5 * A := by sorry
end CollatzFrontier
