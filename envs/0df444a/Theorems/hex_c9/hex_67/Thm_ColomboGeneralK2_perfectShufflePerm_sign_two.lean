-- Prove2me | Theorems.hex_c9.hex_67.Thm_ColomboGeneralK2_perfectShufflePerm_sign_two
-- name    : ColomboGeneralK2.perfectShufflePerm_sign_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:57.945371+00:00
-- url     : https://prove2.me/theorems/c9671af8-f9c2-562a-b7b6-8d13a7f88226
-- title:
--   Colombo General K2: perfect Shuffle Perm sign two
-- statement:
--   The Colombo General K2 construction uses the perfect Shuffle Perm sign two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L218-L221
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L218-L221

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.perfectShufflePerm_sign_two :
    Equiv.Perm.sign (perfectShufflePerm 2) = -1 := by sorry
