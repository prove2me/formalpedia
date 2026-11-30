-- Prove2me | Theorems.hex_55.hex_fb.Thm_HsVirial_graph_nbcBad_iff_generic_nbcBad
-- name    : HsVirial.graph_nbcBad_iff_generic_nbcBad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:07.980212+00:00
-- url     : https://prove2.me/theorems/55fb158a-fd5e-544d-8d01-b4a8ce8c93e0
-- title:
--   Hs Virial: graph nbc Bad iff generic nbc Bad
-- statement:
--   The Hs Virial construction uses the graph nbc Bad iff generic nbc Bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L260-L271
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L260-L271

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

theorem HsVirial.graph_nbcBad_iff_generic_nbcBad
    {G : SimpleGraph V} {M : Matroid (Sym2 V)} {A : Finset (Sym2 V)}
    (hground : M.E = G.edgeSet)
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    IsNBCBad M A ↔ ∃ e, IsGraphNBCandidate G A e := by sorry
