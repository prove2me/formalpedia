-- Prove2me | Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:41:11.300165+00:00
-- url     : https://prove2.me/theorems/5a361de6-0d5a-463f-a1a1-1ec0dbca0866
-- title:
--   Fan Minor Window: last Right val
-- statement:
--   The Fan Minor Window construction uses the last Right val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L232-L233
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L232-L233

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val (W : FanMinorWindow D) (hb : 0 < W.b) :
    (W.lastRight hb : Nat) = W.c + W.b - 1 := by sorry

attribute [defeq] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
