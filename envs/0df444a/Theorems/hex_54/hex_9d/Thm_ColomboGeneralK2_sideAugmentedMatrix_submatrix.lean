-- Prove2me | Theorems.hex_54.hex_9d.Thm_ColomboGeneralK2_sideAugmentedMatrix_submatrix
-- name    : ColomboGeneralK2.sideAugmentedMatrix_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:54.817745+00:00
-- url     : https://prove2.me/theorems/549ddea1-8ed4-50cd-a268-4cf5911146fe
-- title:
--   Colombo General K2: side Augmented Matrix submatrix
-- statement:
--   The Colombo General K2 construction uses the side Augmented Matrix submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L185-L191
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L185-L191

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
omit [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.sideAugmentedMatrix_submatrix {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (t : I) (side : Fin 2) (k : Fin (2 * n + 1)) :
    (sideAugmentedMatrix Z pairs t side).submatrix k.succAbove Fin.succ =
      selectedPairMatrix (eraseFirstPartnerRows Z k) pairs := by sorry
