-- Prove2me | Theorems.hex_d1.hex_0c.Thm_FactorialHypergraph_mem_Tset
-- name    : FactorialHypergraph.mem_Tset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:40.002557+00:00
-- url     : https://prove2.me/theorems/d10c3233-fd67-5b2d-8fc5-d6946e4b1c38
-- title:
--   Factorial Hypergraph: mem Tset
-- statement:
--   The Factorial Hypergraph construction uses the mem Tset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L35-L42
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L35-L42

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mem_Tset {L m a t : ℕ} (hm : 0 < m) :
    t ∈ Tset L m a ↔ (1 ≤ a + m * t ∧ a + m * t ≤ L) := by sorry
