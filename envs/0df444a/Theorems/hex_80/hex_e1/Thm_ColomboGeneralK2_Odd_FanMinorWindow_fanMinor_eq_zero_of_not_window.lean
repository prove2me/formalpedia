-- Prove2me | Theorems.hex_80.hex_e1.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_eq_zero_of_not_window
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_eq_zero_of_not_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:54.025261+00:00
-- url     : https://prove2.me/theorems/80e17eb8-6fc6-5137-b9ab-d4e052aade33
-- title:
--   Fan Minor Window: fan Minor eq zero of not window
-- statement:
--   Outside the exact two-sided seam interval, the canonical minor is zero.
--   This is an arbitrary-order application of the staircase Hall obstruction,
--   not an assumed vanishing of a seam determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L381-L388
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L381-L388

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_eq_zero_of_not_window (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b)
    (hout : ¬ (W.lower hb ≤ W.rho ∧ W.rho ≤ W.upper hell)) :
    W.fanMinor = 0 := by sorry
