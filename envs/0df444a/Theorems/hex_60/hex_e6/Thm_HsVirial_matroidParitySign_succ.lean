-- Prove2me | Theorems.hex_60.hex_e6.Thm_HsVirial_matroidParitySign_succ
-- name    : HsVirial.matroidParitySign_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:57.100082+00:00
-- url     : https://prove2.me/theorems/60e60af4-b74d-5fdd-b034-23d46109ee53
-- title:
--   Hs Virial: matroid Parity Sign succ
-- statement:
--   The Hs Virial construction uses the matroid Parity Sign succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L183-L185
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L183-L185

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

theorem HsVirial.matroidParitySign_succ (n : Nat) :
    matroidParitySign (n + 1) = -matroidParitySign n := by sorry
