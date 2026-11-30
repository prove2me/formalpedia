-- Prove2me | Theorems.hex_7a.hex_a8.Thm_ColomboGeneralK2_Odd_dropFirst_insertGap_dispersion_lt
-- name    : ColomboGeneralK2.Odd.dropFirst_insertGap_dispersion_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:18.727237+00:00
-- url     : https://prove2.me/theorems/7aa8ecbd-6f84-5d91-8ff9-88508e97eb56
-- title:
--   Odd: drop First insert Gap dispersion lt
-- statement:
--   In the first same-order Pluecker branch, deleting the first column of
--   the gap-filled selection strictly raises its first endpoint and therefore
--   strictly decreases dispersion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L323-L348
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L323-L348

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.dropFirst_insertGap_dispersion_lt {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    embeddingDispersion
      ((Fin.succOrderEmb (k + 1)).comp (insertGapOrderEmb e i hgap)) <
        embeddingDispersion e := by sorry
