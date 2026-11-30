-- Prove2me | Theorems.hex_cf.hex_1e.Thm_FactorialHypergraph_geom_tail_le
-- name    : FactorialHypergraph.geom_tail_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:14:35.849316+00:00
-- url     : https://prove2.me/theorems/cf1ee4fc-873d-5421-9638-604fc9311814
-- title:
--   Factorial Hypergraph: geom tail le
-- statement:
--   Geometric tail bound: `∑_{k = 2}^{M} r^k ≤ r²/(1-r)` for `0 ≤ r < 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L96-L118
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L96-L118

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.geom_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ k ∈ Finset.Icc 2 M, r ^ k ≤ r ^ 2 / (1 - r) := by sorry
