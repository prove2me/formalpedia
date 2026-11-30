-- Prove2me | Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
-- name    : ColomboGeneralK2.pairColumnEquiv_right_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:37.822513+00:00
-- url     : https://prove2.me/theorems/9c81893f-dc4d-5916-bfd2-321b20d60e12
-- title:
--   Colombo General K2: pair Column Equiv right val
-- statement:
--   The Colombo General K2 construction uses the pair Column Equiv right val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L86-L88
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L86-L88

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.pairColumnEquiv_right_val (m : Nat) (q : Fin m) :
    ((pairColumnEquiv m (q, 1) : Fin (2 * m)) : Nat) = 2 * q + 1 := by sorry
