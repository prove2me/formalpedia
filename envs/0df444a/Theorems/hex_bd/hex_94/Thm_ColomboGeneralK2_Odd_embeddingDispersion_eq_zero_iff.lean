-- Prove2me | Theorems.hex_bd.hex_94.Thm_ColomboGeneralK2_Odd_embeddingDispersion_eq_zero_iff
-- name    : ColomboGeneralK2.Odd.embeddingDispersion_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:22.519679+00:00
-- url     : https://prove2.me/theorems/bd9482d5-edd3-5c82-93b9-45ff62f1d637
-- title:
--   Odd: embedding Dispersion eq zero iff
-- statement:
--   The Odd construction uses the embedding Dispersion eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L270-L287
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L270-L287

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.embeddingDispersion_eq_zero_iff {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) :
    embeddingDispersion e = 0 ↔ ¬ HasAdjacentGap e := by sorry
