-- Prove2me | Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
-- name    : ColomboGeneralK2.Odd.suffixOrderEmb_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:39:47.00227+00:00
-- url     : https://prove2.me/theorems/9c12bca1-e1b6-4e5d-aff2-a022ff7abfc6
-- title:
--   Odd: suffix Order Emb apply
-- statement:
--   The Odd construction uses the suffix Order Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L48-L50
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L48-L50

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.suffixOrderEmb_apply {a b n : Nat} (e : Fin (a + b) ↪o Fin n)
    (i : Fin b) : suffixOrderEmb e i = e (Fin.natAdd a i) := by sorry

attribute [defeq] ColomboGeneralK2.Odd.suffixOrderEmb_apply
