-- Prove2me | Theorems.hex_c1.hex_12.Thm_FactorialHypergraph_not_twentyfive_dvd_fq
-- name    : FactorialHypergraph.not_twentyfive_dvd_fq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:40.294056+00:00
-- url     : https://prove2.me/theorems/c112f750-0529-5557-a1f9-db775b92a800
-- title:
--   Factorial Hypergraph: not twentyfive dvd fq
-- statement:
--   The root of `f` modulo `5` does not lift to a root modulo `25`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L92-L103
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L92-L103

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.not_twentyfive_dvd_fq (i : ℕ) : ¬ (25 ∣ fq i) := by sorry
