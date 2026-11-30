-- Prove2me | Theorems.hex_8a.hex_ce.Thm_HsVirial_isNBCandidate_iff_graphCycle_circuits
-- name    : HsVirial.isNBCandidate_iff_graphCycle_circuits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:48.71189+00:00
-- url     : https://prove2.me/theorems/8acea2cd-71d9-5370-98dd-5391a4cf0ed3
-- title:
--   Hs Virial: is NBCandidate iff graph Cycle circuits
-- statement:
--   The Hs Virial construction uses the is NBCandidate iff graph Cycle circuits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L231-L238
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L231-L238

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

theorem HsVirial.isNBCandidate_iff_graphCycle_circuits
    {G : SimpleGraph V} {M : Matroid (Sym2 V)} {A : Finset (Sym2 V)} {e : Sym2 V}
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    IsNBCandidate M A e ↔ IsGraphNBCandidate G A e := by sorry
