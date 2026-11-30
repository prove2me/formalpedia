-- Prove2me | Theorems.hex_c9.hex_51.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_two
-- name    : ColomboGeneralK2.groupedSelectedPairMatrix_det_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:51.152802+00:00
-- url     : https://prove2.me/theorems/c951c413-bfac-4952-b4b9-c18d7ab1bfac
-- title:
--   Colombo General K2: grouped Selected Pair Matrix det two
-- statement:
--   The Colombo General K2 construction uses the grouped Selected Pair Matrix det two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L236-L240
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L236-L240

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.groupedSelectedPairMatrix_det_two {R I : Type*} [CommRing R]
    (Z : I → Fin 4 → Fin 2 → R) (pairs : List.Vector I 2) :
    (groupedSelectedPairMatrix Z pairs).det =
      -(selectedPairMatrix Z pairs).det := by sorry
