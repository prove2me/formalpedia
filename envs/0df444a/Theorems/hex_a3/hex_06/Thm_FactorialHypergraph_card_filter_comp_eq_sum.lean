-- Prove2me | Theorems.hex_a3.hex_06.Thm_FactorialHypergraph_card_filter_comp_eq_sum
-- name    : FactorialHypergraph.card_filter_comp_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:24.582658+00:00
-- url     : https://prove2.me/theorems/a3060a47-9bd0-534c-b105-efde24779dcb
-- title:
--   Factorial Hypergraph: card filter comp eq sum
-- statement:
--   Counting fibrewise: `#{t ∈ s : Q (f t)} = ∑_{n ∈ f(s), Q n} #{t ∈ s : f t = n}`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L76-L95
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L76-L95

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_filter_comp_eq_sum (s : Finset ℕ) (f : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((s.filter (fun t => Q (f t))).card : ℝ)
      = ∑ n ∈ (s.image f).filter Q, ((s.filter (fun t => f t = n)).card : ℝ) := by sorry
