-- Prove2me | Theorems.hex_4c.hex_92.Thm_HsVirial_graphNBCandidate_smaller_toggle_iff
-- name    : HsVirial.graphNBCandidate_smaller_toggle_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:31.596134+00:00
-- url     : https://prove2.me/theorems/4c922de5-1b62-58d5-87bb-63c5b8005454
-- title:
--   Hs Virial: graph NBCandidate smaller toggle iff
-- statement:
--   The Hs Virial construction uses the graph NBCandidate smaller toggle iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L190-L223
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L190-L223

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
omit [Fintype V]

theorem HsVirial.graphNBCandidate_smaller_toggle_iff {G : SimpleGraph V} {A : Finset (Sym2 V)}
    {e f : Sym2 V} (hfe : graphEdgeLT f e) :
    IsGraphNBCandidate G (toggleEdge A e) f ↔ IsGraphNBCandidate G A f := by sorry
