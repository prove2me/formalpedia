-- Prove2me | Theorems.hex_58.hex_fe.Thm_FactorialHypergraph_dvd_fq_congr
-- name    : FactorialHypergraph.dvd_fq_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:19:04.852058+00:00
-- url     : https://prove2.me/theorems/58fec4b2-8091-5eb1-bfa7-5e8300e6e9a0
-- title:
--   Factorial Hypergraph: dvd fq congr
-- statement:
--   Divisibility of `f` only depends on the residue class.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L40-L43
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L40-L43

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.dvd_fq_congr {d i j : ℕ} (h : i ≡ j [MOD d]) : d ∣ fq i ↔ d ∣ fq j := by sorry
