-- Prove2me | Theorems.hex_66.hex_f8.Thm_HsVirial_graph_signed_spanning_eq_graph_signed_nbc
-- name    : HsVirial.graph_signed_spanning_eq_graph_signed_nbc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:59.079335+00:00
-- url     : https://prove2.me/theorems/66f8db1a-8195-5813-b277-d468615ef6f3
-- title:
--   Hs Virial: graph signed spanning eq graph signed nbc
-- statement:
--   The Hs Virial construction uses the graph signed spanning eq graph signed nbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L350-L362
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L350-L362

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]

theorem HsVirial.graph_signed_spanning_eq_graph_signed_nbc
    {G : SimpleGraph V} {M : Matroid (Sym2 V)}
    (hground : M.E = G.edgeSet)
    (hspanning : ∀ (A : Finset (Sym2 V)),
      A ⊆ graphEdgeFinset G →
        (M.Spanning (A : Set (Sym2 V)) ↔ IsGraphSpanning G A))
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    (∑ A ∈ graphSpanningSubsets G, matroidParitySign A.card) =
      ∑ A ∈ graphNBCSpanningSubsets G, matroidParitySign A.card := by sorry
