-- Prove2me | Theorems.hex_8a.hex_52.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_left_eq
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanCols_left_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:29.138833+00:00
-- url     : https://prove2.me/theorems/8a524b33-c6b4-5a92-9a56-21353a288f3b
-- title:
--   Fan Minor Window: fan Cols left eq
-- statement:
--   The left portion of `fanCols` is the terminal left-label suffix, not
--   merely an ambient-number interval.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L112-L121
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L112-L121

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanCols_left_eq (W : FanMinorWindow D) (t : Fin W.ell) :
    W.fanCols (Fin.castAdd W.b t) =
      twoFanColumnEquiv m (Sum.inl
        ⟨m - W.ell + (t : Nat), by
          have := W.ell_le
          have := t.isLt
          omega⟩) := by sorry
