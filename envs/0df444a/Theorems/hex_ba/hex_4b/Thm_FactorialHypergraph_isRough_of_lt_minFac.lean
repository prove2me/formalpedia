-- Prove2me | Theorems.hex_ba.hex_4b.Thm_FactorialHypergraph_isRough_of_lt_minFac
-- name    : FactorialHypergraph.isRough_of_lt_minFac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:36.594588+00:00
-- url     : https://prove2.me/theorems/ba4bbd8c-f1b0-41a7-bb60-88db7d7a5f1d
-- title:
--   Factorial Hypergraph: is Rough of lt min Fac
-- statement:
--   `L`-roughness follows from a lower bound on the least prime factor.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean#L105-L107
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean#L105-L107

import Mathlib
import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.isRough_of_lt_minFac {L n : ℕ} (h : L < n.minFac) : IsRough L n := by sorry
