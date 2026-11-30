-- Prove2me | Theorems.hex_5c.hex_73.Thm_FactorialHypergraph_auxiliary_erdos_problem_of_sieve_theorem
-- name    : FactorialHypergraph.auxiliary_erdos_problem_of_sieve_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:37.959621+00:00
-- url     : https://prove2.me/theorems/5c73740d-b7b7-46dd-8eec-3e2c3d86409b
-- title:
--   Factorial Hypergraph: auxiliary erdos problem of sieve theorem
-- statement:
--   **The auxiliary problem suggested by Erdős, CONDITIONAL** on the dimension-one
--   upper-bound sieve: for every large `L` there is an `L`-rough integer `n ∈ (L!, (L+1)!]` such
--   that `n - k!` is a composite number `> 1` for every `1 ≤ k ≤ L`.
--
--   This is **not** Erdős Problem 1059: no primality of `n` is asserted.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Assembly.lean#L79-L85
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Assembly.lean#L79-L85

import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Definitions.hex_54.hex_55.Def_FactorialHypergraph_Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.auxiliary_erdos_problem_of_sieve_theorem (hs : UpperBoundSieveDimOne) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ n : ℕ,
      L.factorial < n ∧
      n ≤ (L + 1).factorial ∧
      (∀ p : ℕ, p.Prime → p ∣ n → L < p) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ (n - k.factorial).Prime ∧ 1 < n - k.factorial := by sorry
