-- Prove2me | Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
-- name    : ColomboGeneralK2.pairColumnEquiv_left_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:37.612406+00:00
-- url     : https://prove2.me/theorems/a586054d-ee89-59e6-9d91-8aa3b3b2d7be
-- title:
--   Colombo General K2: pair Column Equiv left val
-- statement:
--   The Colombo General K2 construction uses the pair Column Equiv left val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L81-L83
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L81-L83

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.pairColumnEquiv_left_val (m : Nat) (q : Fin m) :
    ((pairColumnEquiv m (q, 0) : Fin (2 * m)) : Nat) = 2 * q := by sorry
