-- Prove2me | Theorems.hex_a8.hex_f0.Thm_ColomboGeneralK2_Odd_smallJOne_gap_cols_eq
-- name    : ColomboGeneralK2.Odd.smallJOne_gap_cols_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:42.308799+00:00
-- url     : https://prove2.me/theorems/a8f0a2a9-7306-50e8-ac2b-6dbe598faa11
-- title:
--   Odd: small JOne gap cols eq
-- statement:
--   The Odd construction uses the small JOne gap cols eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L520-L547
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L520-L547

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.smallJOne_gap_cols_eq {c n : Nat}
    (cols : Fin (n + 2) ↪o Fin c) (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    (OddPlucker.smallJOneEmb (gapSlot i) (by
      change (i : Nat) + 1 < n + 2
      omega)).comp (insertGapOrderEmb cols i hgap) =
      (OddPlucker.topEmb n).comp cols := by sorry
