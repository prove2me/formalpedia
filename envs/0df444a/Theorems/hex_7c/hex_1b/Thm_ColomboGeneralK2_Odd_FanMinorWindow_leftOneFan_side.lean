-- Prove2me | Theorems.hex_7c.hex_1b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_side
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:26.446223+00:00
-- url     : https://prove2.me/theorems/7c1b2f00-a35a-5055-9d11-f6c132c75b12
-- title:
--   Fan Minor Window: left One Fan side
-- statement:
--   The Fan Minor Window construction uses the left One Fan side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L48-L49
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L48-L49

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side (W : FanMinorWindow D) :
    W.leftOneFan.side = .left := by sorry

attribute [defeq] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side
