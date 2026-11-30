-- Prove2me | Theorems.hex_9a.hex_8e.Thm_ColomboGeneralK2_Odd_orderEmb_start_add_le
-- name    : ColomboGeneralK2.Odd.orderEmb_start_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:39:44.369076+00:00
-- url     : https://prove2.me/theorems/9a8e5acc-0bdc-5e0c-8d2d-57d442ee9cf8
-- title:
--   Odd: order Emb start add le
-- statement:
--   An increasing selection advances by at least one ambient index at every
--   step.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L220-L230
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L220-L230

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.orderEmb_start_add_le {k n : Nat} (e : Fin (k + 1) ↪o Fin n)
    (i : Fin (k + 1)) : (e 0 : Nat) + (i : Nat) ≤ (e i : Nat) := by sorry
