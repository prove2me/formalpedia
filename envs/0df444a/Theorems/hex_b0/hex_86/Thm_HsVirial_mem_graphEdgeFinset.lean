-- Prove2me | Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
-- name    : HsVirial.mem_graphEdgeFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:28.185188+00:00
-- url     : https://prove2.me/theorems/b086c5ff-ba6e-53b8-a4df-061ea6c5d56d
-- title:
--   Hs Virial: mem graph Edge Finset
-- statement:
--   The Hs Virial construction uses the mem graph Edge Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L33-L36
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L33-L36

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
omit [DecidableEq V]

theorem HsVirial.mem_graphEdgeFinset {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdgeFinset G ↔ e ∈ G.edgeSet := by sorry
