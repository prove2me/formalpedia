-- Prove2me | Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
-- name    : ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:41:12.07948+00:00
-- url     : https://prove2.me/theorems/5fbd6aba-2b4f-55c4-83f8-852a2a032994
-- title:
--   Two Fan Data: merge Open Index val
-- statement:
--   The Two Fan Data construction uses the merge Open Index val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L29-L30
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L29-L30

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val (q : Fin (2 * m)) :
    (D.mergeOpenIndex q : Nat) = m - 1 + (q : Nat) := by sorry

attribute [defeq] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
