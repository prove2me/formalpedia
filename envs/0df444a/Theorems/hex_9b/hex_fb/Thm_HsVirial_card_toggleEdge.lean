-- Prove2me | Theorems.hex_9b.hex_fb.Thm_HsVirial_card_toggleEdge
-- name    : HsVirial.card_toggleEdge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:16.443507+00:00
-- url     : https://prove2.me/theorems/9bfb4d1e-710a-55a0-9174-03cd657fc534
-- title:
--   Hs Virial: card toggle Edge
-- statement:
--   The Hs Virial construction uses the card toggle Edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L88-L90
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L88-L90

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
omit [Fintype α] [LinearOrder α]

theorem HsVirial.card_toggleEdge (A : Finset α) (e : α) :
    (toggleEdge A e).card = if e ∈ A then A.card - 1 else A.card + 1 := by sorry
