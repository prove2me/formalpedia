-- Prove2me | Theorems.hex_6f.hex_9d.Thm_FactorialHypergraph_abs_sum_mul_le_of_antitone
-- name    : FactorialHypergraph.abs_sum_mul_le_of_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:26.202086+00:00
-- url     : https://prove2.me/theorems/6f9d54d8-b9d3-515d-9e4b-95eb4498de79
-- title:
--   Factorial Hypergraph: abs sum mul le of antitone
-- statement:
--   **Discrete Dirichlet test.**  If all partial sums `∑_{M < n ≤ m} c n` are bounded in
--   absolute value by `B`, and `f` is nonnegative and antitone on `(M, ∞)`, then
--   `|∑_{M < n ≤ N} c n f n| ≤ B · f (M+1)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L179-L207
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L179-L207

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.abs_sum_mul_le_of_antitone {c f : ℕ → ℝ} {B : ℝ} {M N : ℕ}
    (hpart : ∀ m, |∑ n ∈ Finset.Ioc M m, c n| ≤ B)
    (hf0 : ∀ n, M < n → 0 ≤ f n) (hanti : ∀ n, M < n → f (n + 1) ≤ f n) :
    |∑ n ∈ Finset.Ioc M N, c n * f n| ≤ B * f (M + 1) := by sorry
