-- Prove2me | Theorems.hex_91.hex_cd.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_q
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:26.474512+00:00
-- url     : https://prove2.me/theorems/91cdb717-8a6b-5e6f-9223-35f203278474
-- title:
--   Fan Minor Window: left One Fan q
-- statement:
--   The Fan Minor Window construction uses the left One Fan q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L54-L55
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L54-L55

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_q (W : FanMinorWindow D) :
    W.leftOneFan.q = W.ell := by sorry

attribute [defeq] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_q
