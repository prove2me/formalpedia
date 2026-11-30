-- Prove2me | Theorems.hex_98.hex_97.Thm_HsVirial_graphicMatroid_isCircuit_iff_graphCircuit
-- name    : HsVirial.graphicMatroid_isCircuit_iff_graphCircuit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:06.742204+00:00
-- url     : https://prove2.me/theorems/989768d4-0464-50f3-b529-fc013bd7daa4
-- title:
--   Hs Virial: graphic Matroid is Circuit iff graph Circuit
-- statement:
--   The Hs Virial construction uses the graphic Matroid is Circuit iff graph Circuit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L323-L354
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L323-L354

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

theorem HsVirial.graphicMatroid_isCircuit_iff_graphCircuit
    {G : SimpleGraph V} {C : Finset (Sym2 V)} :
    (graphicMatroid G).IsCircuit (C : Set (Sym2 V)) ↔
      IsGraphCircuit G C := by sorry
