-- Prove2me | Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
-- name    : ColomboGeneralK2.Odd.OneFanWindow.lastLabel_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:42:37.083685+00:00
-- url     : https://prove2.me/theorems/6d7b3c68-737d-5c2c-8388-d0a032d8eb34
-- title:
--   One Fan Window: last Label val
-- statement:
--   The One Fan Window construction uses the last Label val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L138-L139
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L138-L139

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.lastLabel_val (W : OneFanWindow D) (hq : 0 < W.q) :
    (W.lastLabel hq : Nat) = W.c + W.q - 1 := by sorry

attribute [defeq] ColomboGeneralK2.Odd.OneFanWindow.lastLabel_val
