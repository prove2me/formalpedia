-- Prove2me | Theorems.hex_a3.hex_e9.Thm_FactorialHypergraph_two_not_dvd_fq
-- name    : FactorialHypergraph.two_not_dvd_fq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:29:52.464406+00:00
-- url     : https://prove2.me/theorems/a3e94018-9abd-5543-9ccf-bc5acb587ac2
-- title:
--   Factorial Hypergraph: two not dvd fq
-- statement:
--   `f` has no root modulo `2`: `f(i)` is always odd.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L53-L61
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L53-L61

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.two_not_dvd_fq (i : ℕ) : ¬ (2 ∣ fq i) := by sorry
