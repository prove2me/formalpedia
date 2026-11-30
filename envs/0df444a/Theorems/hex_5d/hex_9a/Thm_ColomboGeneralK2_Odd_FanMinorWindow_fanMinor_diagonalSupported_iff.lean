-- Prove2me | Theorems.hex_5d.hex_9a.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_diagonalSupported_iff
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_diagonalSupported_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:42:12.082161+00:00
-- url     : https://prove2.me/theorems/5d9a8556-5ca5-5eb6-9f29-62a33c6ec7c9
-- title:
--   Fan Minor Window: fan Minor diagonal Supported iff
-- statement:
--   Exact support criterion for a genuine two-sided seam window.  It is the
--   paper's interval `[m + beta(lastRight) - q, alpha(firstLeft)]`, in zero-based
--   row indexing.  The proof uses strict rank growth in both labelled fans; it is
--   not a small-dimensional computation.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L306-L376
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L306-L376

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_diagonalSupported_iff (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
        W.fanRows W.fanCols ↔
      W.lower hb ≤ W.rho ∧ W.rho ≤ W.upper hell := by sorry
