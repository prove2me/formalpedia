-- Prove2me | Theorems.hex_c0.hex_10.Thm_HsVirial_graphNBCandidate_mem_ground
-- name    : HsVirial.graphNBCandidate_mem_ground
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:58.697999+00:00
-- url     : https://prove2.me/theorems/c010a8cb-b985-5326-8762-98bd353b7944
-- title:
--   Hs Virial: graph NBCandidate mem ground
-- statement:
--   The Hs Virial construction uses the graph NBCandidate mem ground property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L138-L141
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L138-L141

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

theorem HsVirial.graphNBCandidate_mem_ground {G : SimpleGraph V} {A : Finset (Sym2 V)} {e : Sym2 V}
    (h : IsGraphNBCandidate G A e) : e ∈ graphEdgeFinset G := by sorry
