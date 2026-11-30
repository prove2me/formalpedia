-- Prove2me | Theorems.hex_7f.hex_c0.Thm_FactorialHypergraph_mem_fiber
-- name    : FactorialHypergraph.mem_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:33:09.20793+00:00
-- url     : https://prove2.me/theorems/7fc06ca3-c28e-4aee-926f-6061043637a9
-- title:
--   Factorial Hypergraph: mem fiber
-- statement:
--   The Factorial Hypergraph construction uses the mem fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean#L34-L36
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean#L34-L36

import Mathlib
import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mem_fiber {L q a k : ℕ} :
    k ∈ fiber L q a ↔ k ∈ V L ∧ k.factorial ≡ a [MOD q] := by sorry
