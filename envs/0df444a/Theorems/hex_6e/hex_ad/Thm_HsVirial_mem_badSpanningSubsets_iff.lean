-- Prove2me | Theorems.hex_6e.hex_ad.Thm_HsVirial_mem_badSpanningSubsets_iff
-- name    : HsVirial.mem_badSpanningSubsets_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:56.433137+00:00
-- url     : https://prove2.me/theorems/6ead12f8-1006-5724-abef-fe75a0bfd6be
-- title:
--   Hs Virial: mem bad Spanning Subsets iff
-- statement:
--   The Hs Virial construction uses the mem bad Spanning Subsets iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L265-L269
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L265-L269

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

theorem HsVirial.mem_badSpanningSubsets_iff {M : Matroid α} {A : Finset α} :
    A ∈ badSpanningSubsets M ↔
      A ∈ spanningSubsets M ∧ IsNBCBad M A := by sorry
