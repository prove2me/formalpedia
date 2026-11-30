-- Prove2me | Theorems.hex_6d.hex_63.Thm_FactorialHypergraph_sum_log_div_mul_pred_bounded
-- name    : FactorialHypergraph.sum_log_div_mul_pred_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:57:17.55791+00:00
-- url     : https://prove2.me/theorems/6d639309-e17d-5d37-96f6-06e933b89e3f
-- title:
--   Factorial Hypergraph: sum log div mul pred bounded
-- statement:
--   `∑_{p ≤ N} log p /(p (p-1))` is bounded uniformly in `N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L212-L264
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L212-L264

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_log_div_mul_pred_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ C := by sorry
