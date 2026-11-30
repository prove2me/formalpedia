-- Prove2me | Theorems.hex_98.hex_27.Thm_ColomboGeneralK2_Odd_FanMinorWindow_right_diagonal_supported_iff
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.right_diagonal_supported_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:48.698039+00:00
-- url     : https://prove2.me/theorems/9827326b-4e8e-4515-9e93-897860fef16f
-- title:
--   Fan Minor Window: right diagonal supported iff
-- statement:
--   The right diagonal entry at a selected block position is in its exact
--   support interval precisely when it exceeds its lower endpoint.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L258-L283
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L258-L283

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.right_diagonal_supported_iff (W : FanMinorWindow D) (t : Fin W.b) :
    ((twoFanCoefficientMatrix_intervalSupport D).lo
        (W.fanCols (Fin.natAdd W.ell t)) ≤
      W.fanRows (Fin.natAdd W.ell t) ∧
      W.fanRows (Fin.natAdd W.ell t) ≤
        (twoFanCoefficientMatrix_intervalSupport D).hi
          (W.fanCols (Fin.natAdd W.ell t))) ↔
      m - 1 + (D.beta ⟨W.c + (t : Nat), by
        have := W.cb_le
        have := t.isLt
        omega⟩ : Nat) ≤ W.rho + W.ell + (t : Nat) := by sorry
