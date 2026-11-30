-- Prove2me | Theorems.hex_77.hex_5e.Thm_ColomboGeneralK2_perfectShufflePerm_sign_one
-- name    : ColomboGeneralK2.perfectShufflePerm_sign_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:57.799144+00:00
-- url     : https://prove2.me/theorems/775ecff8-442f-5ce6-a1bd-1b83975a7b2f
-- title:
--   Colombo General K2: perfect Shuffle Perm sign one
-- statement:
--   The Colombo General K2 construction uses the perfect Shuffle Perm sign one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L213-L216
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L213-L216

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.perfectShufflePerm_sign_one :
    Equiv.Perm.sign (perfectShufflePerm 1) = 1 := by sorry
