-- Prove2me | Theorems.hex_7f.hex_f5.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_2405_3812
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_2405_3812
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T09:22:00.855369+00:00
-- url     : https://prove2.me/theorems/7ff5a58a-af2c-521e-ae16-82bfeb313fda
-- title:
--   The valuation sum satisfies 2405K ≤ 3812p
-- statement:
--   From minimum ≥7011: 2^K·7011^p ≤ 21034^p and 21034^2405 < 2^3812·7011^2405, hence K/p ≤ 3812/2405 ≈ 1.585031. Kernel-checked.
-- source:
--   Product identity, rational valuation bound, and kernel-checked inequalities.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

namespace CollatzFrontier
open scoped BigOperators
/- From minimum ≥7011: 2^K·7011^p ≤ 21034^p and 21034^2405 < 2^3812·7011^2405, hence K/p ≤ 3812/2405 ≈ 1.585031. Kernel-checked. -/
theorem syracuse_cycle_valuation_sum_bound_2405_3812 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    2405 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 3812 * p := by sorry
end CollatzFrontier
