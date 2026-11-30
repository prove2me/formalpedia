-- Prove2me | Theorems.hex_73.hex_70.Thm_HsVirial_fromEdgeSet_le_of_graphForest
-- name    : HsVirial.fromEdgeSet_le_of_graphForest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:00.995131+00:00
-- url     : https://prove2.me/theorems/737031cd-3ad9-5fa6-bd32-7a5d18fbb1d7
-- title:
--   Hs Virial: from Edge Set le of graph Forest
-- statement:
--   The Hs Virial construction uses the from Edge Set le of graph Forest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L357-L362
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L357-L362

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

theorem HsVirial.fromEdgeSet_le_of_graphForest {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : IsGraphForest G A) :
    SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤ G := by sorry
