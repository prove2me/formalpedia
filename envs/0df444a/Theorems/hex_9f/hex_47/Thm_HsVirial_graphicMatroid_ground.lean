-- Prove2me | Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
-- name    : HsVirial.graphicMatroid_ground
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:57.394607+00:00
-- url     : https://prove2.me/theorems/9f470658-9d78-532c-8717-0ab691efba75
-- title:
--   Hs Virial: graphic Matroid ground
-- statement:
--   The Hs Virial construction uses the graphic Matroid ground property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L315-L317
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L315-L317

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

theorem HsVirial.graphicMatroid_ground (G : SimpleGraph V) :
    (graphicMatroid G).E = G.edgeSet := by sorry
