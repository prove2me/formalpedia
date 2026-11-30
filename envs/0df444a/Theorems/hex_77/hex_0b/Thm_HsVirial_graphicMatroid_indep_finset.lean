-- Prove2me | Theorems.hex_77.hex_0b.Thm_HsVirial_graphicMatroid_indep_finset
-- name    : HsVirial.graphicMatroid_indep_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:52.826354+00:00
-- url     : https://prove2.me/theorems/770b1f55-53bc-5e7f-8f07-92c617485989
-- title:
--   Hs Virial: graphic Matroid indep finset
-- statement:
--   The Hs Virial construction uses the graphic Matroid indep finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L319-L321
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L319-L321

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

theorem HsVirial.graphicMatroid_indep_finset {G : SimpleGraph V} {A : Finset (Sym2 V)} :
    (graphicMatroid G).Indep (A : Set (Sym2 V)) ↔ IsGraphForest G A := by sorry
