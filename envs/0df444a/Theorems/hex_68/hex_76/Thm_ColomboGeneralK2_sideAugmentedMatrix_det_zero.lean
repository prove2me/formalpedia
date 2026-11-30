-- Prove2me | Theorems.hex_68.hex_76.Thm_ColomboGeneralK2_sideAugmentedMatrix_det_zero
-- name    : ColomboGeneralK2.sideAugmentedMatrix_det_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:55.305224+00:00
-- url     : https://prove2.me/theorems/68769d0c-6afc-5cb9-b4ce-e133bfd3c9ae
-- title:
--   Colombo General K2: side Augmented Matrix det zero
-- statement:
--   The Colombo General K2 construction uses the side Augmented Matrix det zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L194-L201
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L194-L201

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
omit [LinearOrder I]

theorem ColomboGeneralK2.sideAugmentedMatrix_det_zero {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (h : Fin n) (side : Fin 2) :
    (sideAugmentedMatrix Z pairs (pairs.get h) side).det = 0 := by sorry
