-- Prove2me | Theorems.hex_b4.hex_03.Thm_HsVirial_graph_spanning_finset_eq_matroid_ground
-- name    : HsVirial.graph_spanning_finset_eq_matroid_ground
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:57.868792+00:00
-- url     : https://prove2.me/theorems/b403ad2b-3180-550a-a887-1a96414ad5b6
-- title:
--   Hs Virial: graph spanning finset eq matroid ground
-- statement:
--   The Hs Virial construction uses the graph spanning finset eq matroid ground property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L302-L307
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L302-L307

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
omit [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.graph_spanning_finset_eq_matroid_ground
    {G : SimpleGraph V} {M : Matroid (Sym2 V)}
    (hground : M.E = G.edgeSet) :
    matroidGround M = graphEdgeFinset G := by sorry
