-- Prove2me | Theorems.hex_57.hex_2b.Thm_HsVirial_nbcBase_isBase
-- name    : HsVirial.nbcBase_isBase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:31.915162+00:00
-- url     : https://prove2.me/theorems/572bac0a-2c66-5c4e-a254-1d37bbeedff7
-- title:
--   Hs Virial: nbc Base is Base
-- statement:
--   The Hs Virial construction uses the nbc Base is Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L361-L365
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L361-L365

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

theorem HsVirial.nbcBase_isBase {M : Matroid α} {A : Finset α}
    (hA : A ∈ nbcBaseSubsets M) : M.IsBase (A : Set α) := by sorry
