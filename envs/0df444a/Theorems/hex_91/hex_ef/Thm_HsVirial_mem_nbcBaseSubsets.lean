-- Prove2me | Theorems.hex_91.hex_ef.Thm_HsVirial_mem_nbcBaseSubsets
-- name    : HsVirial.mem_nbcBaseSubsets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:56.861133+00:00
-- url     : https://prove2.me/theorems/91ef7850-e2d0-52e6-88e8-beb74ea15426
-- title:
--   Hs Virial: mem nbc Base Subsets
-- statement:
--   The Hs Virial construction uses the mem nbc Base Subsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L355-L359
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L355-L359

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

theorem HsVirial.mem_nbcBaseSubsets {M : Matroid α} {A : Finset α}
    (hA : A ∈ nbcBaseSubsets M) :
    A ∈ spanningSubsets M ∧ ¬IsNBCBad M A := by sorry
