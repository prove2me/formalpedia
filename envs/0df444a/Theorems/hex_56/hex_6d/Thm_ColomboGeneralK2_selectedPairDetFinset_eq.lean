-- Prove2me | Theorems.hex_56.hex_6d.Thm_ColomboGeneralK2_selectedPairDetFinset_eq
-- name    : ColomboGeneralK2.selectedPairDetFinset_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:39.251213+00:00
-- url     : https://prove2.me/theorems/566db6c5-2905-4fee-aaeb-73790171d2a7
-- title:
--   Colombo General K2: selected Pair Det Finset eq
-- statement:
--   The Colombo General K2 construction uses the selected Pair Det Finset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L134-L137
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L134-L137

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.selectedPairDetFinset_eq {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (S : Finset I) (hs : S.card = m) :
    selectedPairDetFinset Z S = selectedPairDet Z (sortedPairVectorOfCard S hs) := by sorry
