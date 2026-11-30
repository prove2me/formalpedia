-- Prove2me | Theorems.hex_d6.hex_82.Thm_FactorialHypergraph_gMaj_mul_of_coprime
-- name    : FactorialHypergraph.gMaj_mul_of_coprime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:27:40.002144+00:00
-- url     : https://prove2.me/theorems/d6822ed2-a26a-5c80-ac14-0458f779de8f
-- title:
--   Factorial Hypergraph: g Maj mul of coprime
-- statement:
--   The Factorial Hypergraph construction uses the g Maj mul of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L217-L220
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L217-L220

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.gMaj_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    gMaj (m * n) = gMaj m * gMaj n := by sorry
