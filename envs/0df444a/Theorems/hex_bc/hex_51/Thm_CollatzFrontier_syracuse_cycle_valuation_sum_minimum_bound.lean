-- Prove2me | Theorems.hex_bc.hex_51.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_minimum_bound
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_minimum_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:32:49.007042+00:00
-- url     : https://prove2.me/theorems/bc518208-988d-5594-b8a1-15f467c4fc54
-- title:
--   The valuation sum is controlled by the cycle minimum
-- statement:
--   Let m be the minimum of a nontrivial Syracuse cycle and K the sum of v₂(3x+1) over the cycle. Every state x satisfies x ≥ m, so m(3x+1) ≤ (3m+1)x. Multiplying over the period and using the exact product identity gives 2^K·m^p ≤ (3m+1)^p, i.e. 2^{K/p} ≤ 3 + 1/m. This strengthens the constant upper bounds (7/4, 5/3, 13/8, 8/5) and is sharp in form.
-- source:
--   Pointwise monotonicity of (3x+1)/x combined with the exact product identity.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- For a Syracuse cycle with minimum m and valuation sum K, `2^K · m^p ≤ (3m+1)^p`, equivalently `2^K ≤ (3 + 1/m)^p`. Sharp: each state x ≥ m gives `m(3x+1) ≤ (3m+1)x`; multiply and use the exact product identity. -/
theorem syracuse_cycle_valuation_sum_minimum_bound (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * m ^ p ≤ (3 * m + 1) ^ p := by sorry
end CollatzFrontier
