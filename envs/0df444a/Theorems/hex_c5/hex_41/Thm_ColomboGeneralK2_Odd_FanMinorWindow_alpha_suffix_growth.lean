-- Prove2me | Theorems.hex_c5.hex_41.Thm_ColomboGeneralK2_Odd_FanMinorWindow_alpha_suffix_growth
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.alpha_suffix_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:51.297596+00:00
-- url     : https://prove2.me/theorems/c5418474-8a34-5255-b342-42c72a25a3e6
-- title:
--   Fan Minor Window: alpha suffix growth
-- statement:
--   Strict growth of left merge ranks across the terminal suffix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L160-L179
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L160-L179

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.alpha_suffix_growth (W : FanMinorWindow D) (t : Fin W.ell) :
    (D.alpha ⟨m - W.ell, by
      have := W.ell_le
      have ht := t.isLt
      omega⟩ : Nat) + (t : Nat) ≤
      (D.alpha ⟨m - W.ell + (t : Nat), by
        have := W.ell_le
        have := t.isLt
        omega⟩ : Nat) := by sorry
