-- Prove2me | Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
-- name    : ColomboGeneralK2.perfectShufflePerm_grouped_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:47.935733+00:00
-- url     : https://prove2.me/theorems/7210bacf-0096-44e7-ba5d-c979ae28b5a6
-- title:
--   Colombo General K2: perfect Shuffle Perm grouped right
-- statement:
--   The Colombo General K2 construction uses the perfect Shuffle Perm grouped right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L75-L78
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L75-L78

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.perfectShufflePerm_grouped_right (m : Nat) (q : Fin m) :
    perfectShufflePerm m (groupedPairColumnEquiv m (Sum.inr q)) =
      pairColumnEquiv m (q, 1) := by sorry
