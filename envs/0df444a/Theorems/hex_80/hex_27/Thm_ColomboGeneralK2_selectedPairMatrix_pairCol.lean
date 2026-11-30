-- Prove2me | Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
-- name    : ColomboGeneralK2.selectedPairMatrix_pairCol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:47.671849+00:00
-- url     : https://prove2.me/theorems/80273598-db3b-4b21-a4ea-47d21e13aaa6
-- title:
--   Colombo General K2: selected Pair Matrix pair Col
-- statement:
--   The Colombo General K2 construction uses the selected Pair Matrix pair Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L109-L113
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L109-L113

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.selectedPairMatrix_pairCol {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m)
    (row : Fin (2 * m)) (q : Fin m) (side : Fin 2) :
    selectedPairMatrix Z pairs row (pairCol m q side) = Z (pairs.get q) row side := by sorry
