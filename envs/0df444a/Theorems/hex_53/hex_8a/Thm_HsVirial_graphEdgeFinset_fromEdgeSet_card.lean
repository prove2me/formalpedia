-- Prove2me | Theorems.hex_53.hex_8a.Thm_HsVirial_graphEdgeFinset_fromEdgeSet_card
-- name    : HsVirial.graphEdgeFinset_fromEdgeSet_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:27.424105+00:00
-- url     : https://prove2.me/theorems/538a4447-fb7b-573a-b9c7-f5f5c29b74a2
-- title:
--   Hs Virial: graph Edge Finset from Edge Set card
-- statement:
--   The Hs Virial construction uses the graph Edge Finset from Edge Set card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L151-L154
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L151-L154

import Definitions.hex_31.hex_4c.Def_NBCGraph
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_05.hex_6e.Def_GraphicMatroid
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
omit [DecidableEq V]

theorem HsVirial.graphEdgeFinset_fromEdgeSet_card {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ G.edgeSet) :
    (graphEdgeFinset (SimpleGraph.fromEdgeSet (A : Set (Sym2 V)))).card = A.card := by sorry
