-- Prove2me | Theorems.hex_6e.hex_a7.Thm_HsVirial_IsGraphBrokenCircuit_subset_ground
-- name    : HsVirial.IsGraphBrokenCircuit.subset_ground
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:39.675788+00:00
-- url     : https://prove2.me/theorems/6ea7bfe1-1361-5f65-832d-10e942f0b84e
-- title:
--   Is Graph Broken Circuit: subset ground
-- statement:
--   The Is Graph Broken Circuit construction uses the subset ground property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L125-L129
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L125-L129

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

theorem HsVirial.IsGraphBrokenCircuit.subset_ground {G : SimpleGraph V} {B : Finset (Sym2 V)}
    (hB : IsGraphBrokenCircuit G B) : B ⊆ graphEdgeFinset G := by sorry
