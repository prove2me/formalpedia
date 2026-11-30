-- Prove2me | Theorems.hex_ba.hex_42.Thm_HsVirial_leastNBCandidate_le
-- name    : HsVirial.leastNBCandidate_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:05.565223+00:00
-- url     : https://prove2.me/theorems/ba422862-80a2-58f6-bd25-9b02614f3b68
-- title:
--   Hs Virial: least NBCandidate le
-- statement:
--   The Hs Virial construction uses the least NBCandidate le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L69-L73
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L69-L73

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

theorem HsVirial.leastNBCandidate_le {M : Matroid α} {A : Finset α}
    (h : IsNBCBad M A) {e : α} (he : IsNBCandidate M A e) :
    leastNBCandidate M A h ≤ e := by sorry
