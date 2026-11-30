-- Prove2me | Theorems.hex_d7.hex_57.Thm_FactorialHypergraph_sum_vonMangoldt_nonprime_le
-- name    : FactorialHypergraph.sum_vonMangoldt_nonprime_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:56:23.445403+00:00
-- url     : https://prove2.me/theorems/d757fdf2-d365-4ab8-a98a-a62390e263ec
-- title:
--   Factorial Hypergraph: sum von Mangoldt nonprime le
-- statement:
--   The contribution of the proper prime powers, `∑_{n ≤ N, n not prime} Λ(n)/n`, is bounded
--   uniformly in `N`: it is at most `∑_{p ≤ N} log p/(p(p-1))`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L119-L229
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L119-L229

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sum_vonMangoldt_nonprime_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n / n ≤ C := by sorry
