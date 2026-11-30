-- Prove2me | Theorems.hex_aa.hex_6e.Thm_FactorialHypergraph_sieveProduct_le
-- name    : FactorialHypergraph.sieveProduct_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:51.346886+00:00
-- url     : https://prove2.me/theorems/aa6e7878-b7d5-5040-aee7-58c9b5e7dd15
-- title:
--   Factorial Hypergraph: sieve Product le
-- statement:
--   **UNCONDITIONAL.**  (The Mertens/`χ₅` input it uses, `sum_inv_primes_chi5`, is proved
--   unconditionally in `FactorialHypergraph/MertensSecond.lean`; this docstring previously said
--   "CONDITIONAL", which was stale.)
--   `V_m(z) ≤ C h(m)/log z`, uniformly in `m ≥ 1` and `z ≥ 16`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L422-L435
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L422-L435

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sieveProduct_le :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ z : ℝ, 16 ≤ z →
      sieveProduct m z ≤ C * hFactor m / Real.log z := by sorry
