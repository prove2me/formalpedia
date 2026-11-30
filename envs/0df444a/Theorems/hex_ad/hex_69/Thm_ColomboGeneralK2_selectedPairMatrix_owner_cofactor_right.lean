-- Prove2me | Theorems.hex_ad.hex_69.Thm_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_right
-- name    : ColomboGeneralK2.selectedPairMatrix_owner_cofactor_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:05.410424+00:00
-- url     : https://prove2.me/theorems/ad6916eb-4d66-5290-8041-d56058adb3b3
-- title:
--   Colombo General K2: selected Pair Matrix owner cofactor right
-- statement:
--   The Colombo General K2 construction uses the selected Pair Matrix owner cofactor right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L176-L191
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L176-L191

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.selectedPairMatrix_owner_cofactor_right {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) (h : Fin (n + 1)) (k : Fin (2 * n + 1)) :
    ((selectedPairMatrix Z pairs).submatrix Fin.succ
        (pairCol (n + 1) h 1).succAbove).submatrix
          k.succAbove (reducedPairCol h).succAbove =
      selectedPairMatrix (eraseFirstPartnerRows Z k) (erasePairVector pairs h) := by sorry
