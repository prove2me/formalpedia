-- Prove2me | Theorems.hex_87.hex_43.Thm_ColomboGeneralK2_perfectShufflePerm_sign_three
-- name    : ColomboGeneralK2.perfectShufflePerm_sign_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:54.835135+00:00
-- url     : https://prove2.me/theorems/8743b02b-225d-5f67-b95d-f778e189747c
-- title:
--   Colombo General K2: perfect Shuffle Perm sign three
-- statement:
--   The Colombo General K2 construction uses the perfect Shuffle Perm sign three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L223-L226
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L223-L226

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.perfectShufflePerm_sign_three :
    Equiv.Perm.sign (perfectShufflePerm 3) = -1 := by sorry
