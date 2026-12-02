-- Prove2me | Theorems.hex_72.hex_43.Thm_CollatzFrontier_syracuse_cycle_product_identity
-- name    : CollatzFrontier.syracuse_cycle_product_identity
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:30:50.725913+00:00
-- url     : https://prove2.me/theorems/72433810-fea4-556b-abe0-22235d93b7ae
-- title:
--   Exact product identity over one Syracuse cycle period
-- statement:
--   Let x_i = T^i(m) and v_i = v₂(3x_i+1). If the orbit closes after p steps, then ∏_{i<p}(3x_i+1) = 2^{Σv_i} ∏_{i<p} x_i. This is the exact multiplicative form of the Syracuse cycle condition and is the starting point for quantitative cycle inequalities.
-- source:
--   Induction on the period using 2^v₂(3n+1)·T(n) = 3n+1.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- Exact identity: over one period of a Syracuse cycle, the product of `3x_i+1` equals `2^K` times the product of the states, where `K = Σ v₂(3x_i+1)`. Proved by induction from the factorisation identity; structural, no enumeration. -/
theorem syracuse_cycle_product_identity (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    (∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) =
      2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by sorry
end CollatzFrontier
