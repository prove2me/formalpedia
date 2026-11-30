-- Prove2me | Theorems.hex_d9.hex_c0.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_zero
-- name    : ColomboGeneralK2.Odd.TwoFanData.alpha_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:47.574143+00:00
-- url     : https://prove2.me/theorems/d9c049e6-abec-52dc-938a-7e7dea6e918b
-- title:
--   Two Fan Data: alpha zero
-- statement:
--   The first left merge rank is zero.  This is the endpoint part of the
--   Dyck condition, derived from the labelled order rather than stored twice.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L296-L333
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L296-L333

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.TwoFanData.alpha_zero {m : Nat} (D : TwoFanData m) :
    D.alpha ⟨0, by have hm := D.hm; omega⟩ =
      ⟨0, by have hm := D.hm; omega⟩ := by sorry
