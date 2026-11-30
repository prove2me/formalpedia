-- Prove2me | Theorems.hex_aa.hex_ec.Thm_ColomboGeneralK2_Odd_OneFanWindow_rightPoints_strictMono
-- name    : ColomboGeneralK2.Odd.OneFanWindow.rightPoints_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:58.419782+00:00
-- url     : https://prove2.me/theorems/aaececfd-8f12-5a3b-aafc-21256af73413
-- title:
--   One Fan Window: right Points strict Mono
-- statement:
--   The One Fan Window construction uses the right Points strict Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L116-L121
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L116-L121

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

theorem ColomboGeneralK2.Odd.OneFanWindow.rightPoints_strictMono (W : OneFanWindow D) : StrictMono W.rightPoints := by sorry
