-- Prove2me | Theorems.hex_62.hex_7a.Thm_ColomboGeneralK2_Odd_FanMinorWindow_left_diagonal_supported_iff
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.left_diagonal_supported_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:40.137248+00:00
-- url     : https://prove2.me/theorems/627a2fc1-9d4a-481b-86a5-17776f230f73
-- title:
--   Fan Minor Window: left diagonal supported iff
-- statement:
--   The left diagonal entry at a selected suffix position is in its exact
--   support interval precisely when it does not exceed its upper endpoint.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L237-L254
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L237-L254

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.left_diagonal_supported_iff (W : FanMinorWindow D) (t : Fin W.ell) :
    ((twoFanCoefficientMatrix_intervalSupport D).lo
        (W.fanCols (Fin.castAdd W.b t)) ≤
      W.fanRows (Fin.castAdd W.b t) ∧
      W.fanRows (Fin.castAdd W.b t) ≤
        (twoFanCoefficientMatrix_intervalSupport D).hi
          (W.fanCols (Fin.castAdd W.b t))) ↔
      W.rho + (t : Nat) ≤
        (D.alpha ⟨m - W.ell + (t : Nat), by
          have := W.ell_le
          have := t.isLt
          omega⟩ : Nat) := by sorry
