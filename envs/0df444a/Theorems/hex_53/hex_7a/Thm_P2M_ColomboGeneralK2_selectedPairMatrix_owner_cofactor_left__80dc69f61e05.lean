-- Prove2me | Theorems.hex_53.hex_7a.Thm_P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_left__80dc69f61e05
-- name    : P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_left__80dc69f61e05
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:22.736876+00:00
-- url     : https://prove2.me/theorems/537ad340-9903-5c8d-94ca-40790457713b
-- title:
--   P2 M Colombo General K2 selected Pair Matrix owner cofactor left  80dc69f61e05: P2 M Colombo General K2 selected Pair Matrix owner cofactor left  80dc69f61e05
-- statement:
--   The P2 M Colombo General K2 selected Pair Matrix owner cofactor left  80dc69f61e05 construction uses the P2 M Colombo General K2 selected Pair Matrix owner cofactor left  80dc69f61e05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L220-L227
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L220-L227

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_left__80dc69f61e05 {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) (h : Fin (n + 1)) (k : Fin (2 * n + 1)) :
    ((selectedPairMatrix Z pairs).submatrix Fin.succ
        ((pairColumnEquiv (n + 1)) (h, 0)).succAbove).submatrix
          k.succAbove (reducedPairCol h).succAbove =
      selectedPairMatrix (eraseFirstPartnerRows Z k) (erasePairVector pairs h) := by sorry

alias «ColomboGeneralK2».«selectedPairMatrix_owner_cofactor_left'» := P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_left__80dc69f61e05
