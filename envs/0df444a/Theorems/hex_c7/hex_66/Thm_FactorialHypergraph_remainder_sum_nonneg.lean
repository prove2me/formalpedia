-- Prove2me | Theorems.hex_c7.hex_66.Thm_FactorialHypergraph_remainder_sum_nonneg
-- name    : FactorialHypergraph.remainder_sum_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:49:21.61665+00:00
-- url     : https://prove2.me/theorems/c766a810-f904-5b6e-b35f-4d058f1e996f
-- title:
--   Factorial Hypergraph: remainder sum nonneg
-- statement:
--   The Factorial Hypergraph construction uses the remainder sum nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L253-L257
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L253-L257

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.remainder_sum_nonneg (P : Finset ℕ) (A : Finset ℕ) (a : ℕ → ℝ) (rho : ℕ → ℝ) (X D : ℝ) :
    0 ≤ ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D),
        |(∑ n ∈ A with (d ∣ n), a n) - X * rho d / (d : ℝ)| := by sorry
