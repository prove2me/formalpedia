-- Prove2me | Theorems.hex_cf.hex_1d.Thm_HsVirial_toggle_mem_badSpanningSubsets
-- name    : HsVirial.toggle_mem_badSpanningSubsets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:56.315913+00:00
-- url     : https://prove2.me/theorems/cf1deee4-fb8d-519a-8dea-f198080cd933
-- title:
--   Hs Virial: toggle mem bad Spanning Subsets
-- statement:
--   The Hs Virial construction uses the toggle mem bad Spanning Subsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L271-L292
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L271-L292

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

theorem HsVirial.toggle_mem_badSpanningSubsets {M : Matroid α} {A : Finset α}
    (hA : A ∈ badSpanningSubsets M) :
    toggleEdge A (leastNBCandidate M A (mem_badSpanningSubsets hA).2) ∈
      badSpanningSubsets M := by sorry
