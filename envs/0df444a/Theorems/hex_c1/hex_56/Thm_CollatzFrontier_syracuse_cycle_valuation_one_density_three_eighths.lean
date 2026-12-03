-- Prove2me | Theorems.hex_c1.hex_56.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_three_eighths
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_three_eighths
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:20:24.106705+00:00
-- url     : https://prove2.me/theorems/c156023d-ac55-5a15-8b58-b0cd10a61735
-- title:
--   Valuation-one states occupy at least three eighths of a cycle
-- statement:
--   Every nontrivial Syracuse cycle has at least 3/8 of its states with v₂(3x+1)=1, improving the earlier 1/3 bound. From K ≥ A+2B+3C and 8K ≤ 13p we get 8(A+2B+3C) ≤ 13(A+B+C), i.e. 3B+11C ≤ 5A; with p=A+B+C this gives 3p ≤ 8A.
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
/-- In a nontrivial Syracuse cycle of period p, the number A of states with `v₂(3x+1) = 1` satisfies `3 * p ≤ 8 * A`, improving `p ≤ 3A`. From `A + 2B + 3C ≤ K`, `8K ≤ 13p` and `p = A+B+C`; no enumeration. -/
theorem syracuse_cycle_valuation_one_density_three_eighths (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    3 * p ≤ 8 * A := by sorry
end CollatzFrontier
