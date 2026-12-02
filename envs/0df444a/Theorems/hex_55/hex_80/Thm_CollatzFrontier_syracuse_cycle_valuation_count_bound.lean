-- Prove2me | Theorems.hex_55.hex_80.Thm_CollatzFrontier_syracuse_cycle_valuation_count_bound
-- name    : CollatzFrontier.syracuse_cycle_valuation_count_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:20:30.617339+00:00
-- url     : https://prove2.me/theorems/5580183f-b365-51da-9019-79dbd5d5c946
-- title:
--   Cycle valuation sum dominated by the count of deep-descent states
-- statement:
--   For a nontrivial Syracuse cycle period p, let c be the number of states whose 3x+1 has 2-adic valuation at least two. Then the total valuation over the period is at least p+c, and c ≥ 1 since the state entering the minimum is a deep descent.
-- source:
--   Refinement of the cycle valuation-sum bound with an explicit descent count.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- Over one period of a nontrivial Syracuse cycle let `c = #{k < p : 2 ≤ v₂(3x_k+1)}`. Then `p + c ≤ Σ_k v₂(3x_k+1)`, and `c ≥ 1` because the state entering the minimum has valuation at least two. Structural Finset bound; no enumeration. -/
theorem syracuse_cycle_valuation_count_bound (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hip : i ≤ p) (hpred : syracuseStep^[i] m = m) :
    (p + (Finset.filter (fun k => 2 ≤ (3 * syracuseStep^[k] m + 1).factorization 2) (Finset.range p)).card
        ≤ ∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2) ∧
    1 ≤ (Finset.filter (fun k => 2 ≤ (3 * syracuseStep^[k] m + 1).factorization 2) (Finset.range p)).card := by sorry
end CollatzFrontier
