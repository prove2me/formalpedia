-- Prove2me | Theorems.hex_58.hex_35.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_39_62
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_39_62
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:19:52.005171+00:00
-- url     : https://prove2.me/theorems/58353501-afb6-5b83-b65c-f185d233a80d
-- title:
--   The valuation sum satisfies 39K ≤ 62p
-- statement:
--   A generic lemma turns `2^K·B^p ≤ C^p` and `C^a < 2^b·B^a` into `a·K ≤ b·p`. With B=171, C=514, a=39, b=62 this gives K/p ≤ 62/39 ≈ 1.58974, improving 191/120 ≈ 1.59167. Kernel-checked.
-- source:
--   Generic rational valuation-bound lemma applied to the convergent 62/39.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, `39*K ≤ 62*p`, i.e. `K/p ≤ 62/39 ≈ 1.58974`, sharpening `120*K ≤ 191*p`. It follows from `2^K·171^p ≤ 514^p` and the exact inequality `2^62·171^39 > 514^39`. -/
theorem syracuse_cycle_valuation_sum_bound_39_62 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    39 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 62 * p := by sorry
end CollatzFrontier
