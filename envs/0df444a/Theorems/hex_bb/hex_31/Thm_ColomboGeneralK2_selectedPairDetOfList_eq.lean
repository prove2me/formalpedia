-- Prove2me | Theorems.hex_bb.hex_31.Thm_ColomboGeneralK2_selectedPairDetOfList_eq
-- name    : ColomboGeneralK2.selectedPairDetOfList_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:13.059322+00:00
-- url     : https://prove2.me/theorems/bb31a05e-e412-54f6-9b68-d10adbbd46f1
-- title:
--   Colombo General K2: selected Pair Det Of List eq
-- statement:
--   The Colombo General K2 construction uses the selected Pair Det Of List eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L78-L81
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L78-L81

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R]

theorem ColomboGeneralK2.selectedPairDetOfList_eq {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (pairs : List I) (h : pairs.length = m) :
    selectedPairDetOfList Z pairs = selectedPairDet Z ⟨pairs, h⟩ := by sorry
