-- Prove2me | Theorems.hex_92.hex_b4.Thm_FactorialHypergraph_sieveProduct_le_mul_hFactor
-- name    : FactorialHypergraph.sieveProduct_le_mul_hFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:58.965712+00:00
-- url     : https://prove2.me/theorems/92b4fcbf-2442-484c-8eaa-a81b79195af5
-- title:
--   Factorial Hypergraph: sieve Product le mul h Factor
-- statement:
--   Deleting from the sieve product the primes dividing `m` costs at most a factor `h(m)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L229-L316
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L229-L316

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sieveProduct_le_mul_hFactor (m : ℕ) (hm : 0 < m) (z : ℝ) :
    sieveProduct m z ≤ sieveProduct 1 z * hFactor m := by sorry
