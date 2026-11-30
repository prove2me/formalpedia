-- Prove2me | Theorems.hex_b5.hex_ce.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_right_eq
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanCols_right_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:40.904435+00:00
-- url     : https://prove2.me/theorems/b5ce2bd6-a0f0-5141-87b1-22a7f3ba123f
-- title:
--   Fan Minor Window: fan Cols right eq
-- statement:
--   The right portion of `fanCols` is the consecutive labelled right block.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L124-L134
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L124-L134

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanCols_right_eq (W : FanMinorWindow D) (t : Fin W.b) :
    W.fanCols (Fin.natAdd W.ell t) =
      twoFanColumnEquiv m (Sum.inr
        ⟨W.c + (t : Nat), by
          have := W.cb_le
          have := t.isLt
          omega⟩) := by sorry
