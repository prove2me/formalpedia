-- Prove2me | Theorems.hex_a4.hex_8b.Thm_FactorialHypergraph_card_complement_pairs
-- name    : FactorialHypergraph.card_complement_pairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:06.756206+00:00
-- url     : https://prove2.me/theorems/a48b1e7a-08e1-5cfc-a68c-93cf3146204b
-- title:
--   Factorial Hypergraph: card complement pairs
-- statement:
--   The complement of the selected pairs inside `V_L` has exactly `L - 1 - 2|I|`
--   elements.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L297-L322
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L297-L322

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_complement_pairs {L : ℕ} (I : Finset ℕ)
    (hI : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i + 2 ≠ j ∧ j + 2 ≠ i) :
    ((V L) \ (I.biUnion (fun i => ({i, i + 2} : Finset ℕ)))).card + 2 * I.card = L - 1 := by sorry
