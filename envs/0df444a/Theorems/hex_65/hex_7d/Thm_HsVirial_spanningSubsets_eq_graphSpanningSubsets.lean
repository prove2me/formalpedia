-- Prove2me | Theorems.hex_65.hex_7d.Thm_HsVirial_spanningSubsets_eq_graphSpanningSubsets
-- name    : HsVirial.spanningSubsets_eq_graphSpanningSubsets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:47.671824+00:00
-- url     : https://prove2.me/theorems/657da8be-003d-558c-8ead-002fb6a1f5ef
-- title:
--   Hs Virial: spanning Subsets eq graph Spanning Subsets
-- statement:
--   The Hs Virial construction uses the spanning Subsets eq graph Spanning Subsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L310-L330
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L310-L330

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

theorem HsVirial.spanningSubsets_eq_graphSpanningSubsets
    {G : SimpleGraph V} {M : Matroid (Sym2 V)}
    (hground : M.E = G.edgeSet)
    (hspanning : ∀ (A : Finset (Sym2 V)),
      A ⊆ graphEdgeFinset G →
        (M.Spanning (A : Set (Sym2 V)) ↔ IsGraphSpanning G A)) :
    spanningSubsets M = graphSpanningSubsets G := by sorry
