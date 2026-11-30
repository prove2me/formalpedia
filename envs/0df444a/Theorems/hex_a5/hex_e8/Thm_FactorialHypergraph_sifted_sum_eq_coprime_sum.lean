-- Prove2me | Theorems.hex_a5.hex_e8.Thm_FactorialHypergraph_sifted_sum_eq_coprime_sum
-- name    : FactorialHypergraph.sifted_sum_eq_coprime_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:21.738916+00:00
-- url     : https://prove2.me/theorems/a5e88e2c-8368-4823-b3c4-24c008284e76
-- title:
--   Factorial Hypergraph: sifted sum eq coprime sum
-- statement:
--   **The Lean sifted sum is exactly `S(A, P) = ∑_{(n, P) = 1} a_n`.**  For a finite set `P` of
--   primes, "no prime of `P` divides `n`" is the same condition as `(n, ∏_{ℓ ∈ P} ℓ) = 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L285-L300
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L285-L300

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sifted_sum_eq_coprime_sum {P : Finset ℕ} (hP : ∀ ℓ ∈ P, Nat.Prime ℓ)
    (A : Finset ℕ) (a : ℕ → ℝ) :
    ∑ n ∈ A with (∀ ℓ ∈ P, ¬ (ℓ ∣ n)), a n
      = ∑ n ∈ A with Nat.Coprime n (∏ ℓ ∈ P, ℓ), a n := by sorry
