-- Prove2me | Theorems.hex_b8.hex_b1.Thm_ColomboGeneralK2_Odd_FanMinorWindow_large_seam_width_one
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.large_seam_width_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:03.527906+00:00
-- url     : https://prove2.me/theorems/b8b17917-b5f6-5683-a26e-06ce8b355611
-- title:
--   Fan Minor Window: large seam width one
-- statement:
--   A seam window of order at least `m` has support interval of width at
--   most one.  In zero-based notation this is `upper ≤ lower + 1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWidthOne.lean#L83-L140
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWidthOne.lean#L83-L140

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.large_seam_width_one (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : m ≤ W.q) :
    W.upper hell ≤ W.lower hb + 1 := by sorry
