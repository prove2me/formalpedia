-- Prove2me | Theorems.hex_61.hex_d9.Thm_HsVirial_badSpanningSum_zero
-- name    : HsVirial.badSpanningSum_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:34.636135+00:00
-- url     : https://prove2.me/theorems/61d96136-5aa6-5a2a-933b-d40ef1132435
-- title:
--   Hs Virial: bad Spanning Sum zero
-- statement:
--   The Hs Virial construction uses the bad Spanning Sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L373-L393
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L373-L393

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

theorem HsVirial.badSpanningSum_zero (M : Matroid α) :
    (∑ A ∈ badSpanningSubsets M, matroidParitySign A.card) = 0 := by sorry
