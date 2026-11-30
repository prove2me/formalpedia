-- Prove2me | Theorems.hex_5d.hex_ec.Thm_FactorialHypergraph_sieveProduct_eq_chi
-- name    : FactorialHypergraph.sieveProduct_eq_chi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:14:36.885686+00:00
-- url     : https://prove2.me/theorems/5dec7a65-b351-55d3-a82d-689ed4150014
-- title:
--   Factorial Hypergraph: sieve Product eq chi
-- statement:
--   Only the primes with `χ₅ = 1` contribute to the sieve product.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L188-L196
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L188-L196

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sieveProduct_eq_chi (m : ℕ) (z : ℝ) :
    sieveProduct m z = ∏ ℓ ∈ sievePrimes m z with (ℓ % 5 = 1 ∨ ℓ % 5 = 4),
      (1 - 2 / (ℓ : ℝ)) := by sorry
