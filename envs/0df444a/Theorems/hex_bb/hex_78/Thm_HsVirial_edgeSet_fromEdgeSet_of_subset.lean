-- Prove2me | Theorems.hex_bb.hex_78.Thm_HsVirial_edgeSet_fromEdgeSet_of_subset
-- name    : HsVirial.edgeSet_fromEdgeSet_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:54.79914+00:00
-- url     : https://prove2.me/theorems/bb786564-e4b3-5d8b-9dd6-eef86d41e43e
-- title:
--   Hs Virial: edge Set from Edge Set of subset
-- statement:
--   The Hs Virial construction uses the edge Set from Edge Set of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L134-L141
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L134-L141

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
omit [Fintype V] [DecidableEq V]

theorem HsVirial.edgeSet_fromEdgeSet_of_subset {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).edgeSet = (A : Set (Sym2 V)) := by sorry
