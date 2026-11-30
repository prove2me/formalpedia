-- Prove2me | Theorems.hex_83.hex_c1.Thm_HsVirial_IsGraphCycle_nonempty
-- name    : HsVirial.IsGraphCycle.nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:48.120057+00:00
-- url     : https://prove2.me/theorems/83c1d8bc-e3f9-5ba5-834e-6c1c4690472b
-- title:
--   Is Graph Cycle: nonempty
-- statement:
--   The Is Graph Cycle construction uses the nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L85-L88
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L85-L88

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

theorem HsVirial.IsGraphCycle.nonempty {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsGraphCycle G C) : C.Nonempty := by sorry
