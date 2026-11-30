-- Prove2me | Theorems.hex_69.hex_94.Thm_FactorialHypergraph_sum_Ioc_by_parts
-- name    : FactorialHypergraph.sum_Ioc_by_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:47:27.890568+00:00
-- url     : https://prove2.me/theorems/69947a27-b87d-591a-bdd2-84cf3e0cbe1a
-- title:
--   Factorial Hypergraph: sum Ioc by parts
-- statement:
--   Summation by parts on `Ioc M N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L164-L174
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L164-L174

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_Ioc_by_parts (c f : ℕ → ℝ) (M : ℕ) {N : ℕ} (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, c n * f n
      = (∑ n ∈ Finset.Ioc M N, c n) * f N
        + ∑ n ∈ Finset.Ico (M + 1) N, (∑ k ∈ Finset.Ioc M n, c k) * (f n - f (n + 1)) := by sorry
