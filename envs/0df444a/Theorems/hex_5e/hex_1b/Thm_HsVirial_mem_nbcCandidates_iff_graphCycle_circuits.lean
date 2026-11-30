-- Prove2me | Theorems.hex_5e.hex_1b.Thm_HsVirial_mem_nbcCandidates_iff_graphCycle_circuits
-- name    : HsVirial.mem_nbcCandidates_iff_graphCycle_circuits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:05.811122+00:00
-- url     : https://prove2.me/theorems/5e1bbee5-f010-5d16-9cfd-b8ccb32b9e6b
-- title:
--   Hs Virial: mem nbc Candidates iff graph Cycle circuits
-- statement:
--   The Hs Virial construction uses the mem nbc Candidates iff graph Cycle circuits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L240-L248
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L240-L248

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

theorem HsVirial.mem_nbcCandidates_iff_graphCycle_circuits
    {G : SimpleGraph V} {M : Matroid (Sym2 V)} {A : Finset (Sym2 V)} {e : Sym2 V}
    (hground : M.E = G.edgeSet)
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    e ∈ nbcCandidates M A ↔
      e ∈ graphEdgeFinset G ∧ IsGraphNBCandidate G A e := by sorry
