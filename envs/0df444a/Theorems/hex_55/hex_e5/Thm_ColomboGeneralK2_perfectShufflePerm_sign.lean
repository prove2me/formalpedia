-- Prove2me | Theorems.hex_55.hex_e5.Thm_ColomboGeneralK2_perfectShufflePerm_sign
-- name    : ColomboGeneralK2.perfectShufflePerm_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:47.143542+00:00
-- url     : https://prove2.me/theorems/55e58817-d2bb-569b-b1b2-ed2a0151fe89
-- title:
--   Colombo General K2: perfect Shuffle Perm sign
-- statement:
--   The sign of the perfect shuffle is its number of left/right crossings.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L148-L190
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L148-L190

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.perfectShufflePerm_sign (m : Nat) :
    Equiv.Perm.sign (perfectShufflePerm m) = (-1 : ℤˣ) ^ (m.choose 2) := by sorry
