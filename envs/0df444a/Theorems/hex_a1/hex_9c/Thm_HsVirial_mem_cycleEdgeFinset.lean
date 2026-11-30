-- Prove2me | Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
-- name    : HsVirial.mem_cycleEdgeFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:31.522471+00:00
-- url     : https://prove2.me/theorems/a19c97c8-cea5-5e9a-979f-aa919b52b723
-- title:
--   Hs Virial: mem cycle Edge Finset
-- statement:
--   The Hs Virial construction uses the mem cycle Edge Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L50-L52
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L50-L52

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
omit [Fintype V]

theorem HsVirial.mem_cycleEdgeFinset {G : SimpleGraph V} {v : V} {c : G.Walk v v} {e : Sym2 V} :
    e ∈ cycleEdgeFinset c ↔ e ∈ c.edges := by sorry
