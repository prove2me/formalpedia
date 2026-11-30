-- Prove2me | Theorems.hex_81.hex_61.Thm_HsVirial_cycleEdgeFinset_nonempty
-- name    : HsVirial.cycleEdgeFinset_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:46.082396+00:00
-- url     : https://prove2.me/theorems/816153d8-af9e-53dc-926c-a1e8c0bc3036
-- title:
--   Hs Virial: cycle Edge Finset nonempty
-- statement:
--   The Hs Virial construction uses the cycle Edge Finset nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L70-L74
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L70-L74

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

theorem HsVirial.cycleEdgeFinset_nonempty {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) : (cycleEdgeFinset c).Nonempty := by sorry
