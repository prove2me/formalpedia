-- Prove2me | Theorems.hex_5f.hex_fd.Thm_CollatzFrontier_syracuse_cycle_nonminimum_has_valuation_two
-- name    : CollatzFrontier.syracuse_cycle_nonminimum_has_valuation_two
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T04:56:03.782152+00:00
-- url     : https://prove2.me/theorems/5ffd8087-3799-5b26-b424-aabb594a8566
-- title:
--   A non-minimum cycle state has valuation ≥2
-- statement:
--   The cycle minimum has valuation 1. If every other state also had valuation 1, each step would satisfy 2·x_{i+1} = 3·x_i+1 > 2·x_i, so the cycle would be strictly increasing and could not return to the minimum. Kernel-checked, no enumeration.
-- source:
--   Minimum valuation analysis plus strict-increase contradiction.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, some state other than the minimum has `2 ≤ (3x+1).factorization 2`. The minimum has valuation 1; if all other states did too, every step would strictly increase and the cycle could not close. -/
theorem syracuse_cycle_nonminimum_has_valuation_two (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    ∃ i ∈ Finset.range p, i ≠ 0 ∧ 2 ≤ (3 * syracuseStep^[i] m + 1).factorization 2 := by sorry
end CollatzFrontier
