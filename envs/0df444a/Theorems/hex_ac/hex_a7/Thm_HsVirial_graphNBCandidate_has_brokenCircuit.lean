-- Prove2me | Theorems.hex_ac.hex_a7.Thm_HsVirial_graphNBCandidate_has_brokenCircuit
-- name    : HsVirial.graphNBCandidate_has_brokenCircuit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:00.833371+00:00
-- url     : https://prove2.me/theorems/aca7b526-86d6-5f2b-b202-9828610e4521
-- title:
--   Hs Virial: graph NBCandidate has broken Circuit
-- statement:
--   The Hs Virial construction uses the graph NBCandidate has broken Circuit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L144-L150
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L144-L150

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

theorem HsVirial.graphNBCandidate_has_brokenCircuit {G : SimpleGraph V} {A : Finset (Sym2 V)}
    {e : Sym2 V} (h : IsGraphNBCandidate G A e) :
    ∃ B : Finset (Sym2 V),
      IsGraphBrokenCircuit G B ∧ (B : Set (Sym2 V)) ⊆ (A : Set (Sym2 V)) := by sorry
