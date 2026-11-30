-- Prove2me | Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
-- name    : ColomboGeneralK2.Odd.prefixOrderEmb_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:39:47.865359+00:00
-- url     : https://prove2.me/theorems/cad90649-9cf8-474e-9562-7e3d42393e56
-- title:
--   Odd: prefix Order Emb apply
-- statement:
--   The Odd construction uses the prefix Order Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L43-L45
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L43-L45

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.prefixOrderEmb_apply {a b n : Nat} (e : Fin (a + b) ↪o Fin n)
    (i : Fin a) : prefixOrderEmb e i = e (Fin.castAdd b i) := by sorry

attribute [defeq] ColomboGeneralK2.Odd.prefixOrderEmb_apply
