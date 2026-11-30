-- Prove2me | Theorems.hex_60.hex_ce.Thm_FactorialHypergraph_squarefree_prod_primes
-- name    : FactorialHypergraph.squarefree_prod_primes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:49:11.752662+00:00
-- url     : https://prove2.me/theorems/60ce7136-8891-5317-9740-f6a28fb4cb69
-- title:
--   Factorial Hypergraph: squarefree prod primes
-- statement:
--   A product of distinct primes is squarefree.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L38-L50
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L38-L50

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.squarefree_prod_primes {P : Finset ℕ} (hP : ∀ ℓ ∈ P, Nat.Prime ℓ) :
    Squarefree (∏ ℓ ∈ P, ℓ) := by sorry
