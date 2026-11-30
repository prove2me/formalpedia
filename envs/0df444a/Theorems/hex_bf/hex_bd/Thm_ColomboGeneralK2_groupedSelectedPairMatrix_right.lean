-- Prove2me | Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
-- name    : ColomboGeneralK2.groupedSelectedPairMatrix_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:41.524307+00:00
-- url     : https://prove2.me/theorems/bfbde674-64ee-50f9-b9dd-0282d8c970fa
-- title:
--   Colombo General K2: grouped Selected Pair Matrix right
-- statement:
--   The Colombo General K2 construction uses the grouped Selected Pair Matrix right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L110-L116
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L110-L116

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.groupedSelectedPairMatrix_right {R I : Type*} {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m)
    (row : Fin (2 * m)) (q : Fin m) :
    groupedSelectedPairMatrix Z pairs row
        (groupedPairColumnEquiv m (Sum.inr q)) =
      Z (pairs.get q) row 1 := by sorry
