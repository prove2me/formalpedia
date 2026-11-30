-- Prove2me | Theorems.hex_9b.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_lt_beta
-- name    : ColomboGeneralK2.Odd.TwoFanData.alpha_lt_beta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:43.271404+00:00
-- url     : https://prove2.me/theorems/9bbd9e2b-c585-509e-9c7e-bd250841e9e2
-- title:
--   Two Fan Data: alpha lt beta
-- statement:
--   The two occurrences carrying one label occur in the Dyck order.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L108-L110
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L108-L110

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.TwoFanData.alpha_lt_beta {m : Nat} (D : TwoFanData m) (j : Fin m) :
    D.alpha j < D.beta j := by sorry
