-- Prove2me | Theorems.hex_6a.hex_91.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_side
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_side
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:24.253193+00:00
-- url     : https://prove2.me/theorems/6a91addf-5a13-54e5-a1b1-8ece64bdbf5c
-- title:
--   Fan Minor Window: right One Fan side
-- statement:
--   The Fan Minor Window construction uses the right One Fan side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L51-L52
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L51-L52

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_side (W : FanMinorWindow D) :
    W.rightOneFan.side = .right := by sorry

attribute [defeq] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_side
