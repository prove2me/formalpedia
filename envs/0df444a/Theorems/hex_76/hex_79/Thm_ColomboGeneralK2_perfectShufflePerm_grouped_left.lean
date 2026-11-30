-- Prove2me | Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
-- name    : ColomboGeneralK2.perfectShufflePerm_grouped_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:37.871555+00:00
-- url     : https://prove2.me/theorems/76796aae-31fd-5680-86ce-b2ab25285b66
-- title:
--   Colombo General K2: perfect Shuffle Perm grouped left
-- statement:
--   The Colombo General K2 construction uses the perfect Shuffle Perm grouped left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L69-L72
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L69-L72

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.perfectShufflePerm_grouped_left (m : Nat) (q : Fin m) :
    perfectShufflePerm m (groupedPairColumnEquiv m (Sum.inl q)) =
      pairColumnEquiv m (q, 0) := by sorry
