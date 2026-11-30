-- Prove2me | Theorems.hex_79.hex_f1.Thm_FactorialHypergraph_card_primesLE_eq_primeCounting
-- name    : FactorialHypergraph.card_primesLE_eq_primeCounting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:39:47.541196+00:00
-- url     : https://prove2.me/theorems/79f19eba-9949-5f0a-bcd2-a2c0fd23d633
-- title:
--   Factorial Hypergraph: card primes LE eq prime Counting
-- statement:
--   The project's counting function `#{p ≤ n : p prime}` is mathlib's `Nat.primeCounting`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L139-L140
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L139-L140

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.card_primesLE_eq_primeCounting (n : ℕ) : (primesLE n).card = Nat.primeCounting n := by sorry
