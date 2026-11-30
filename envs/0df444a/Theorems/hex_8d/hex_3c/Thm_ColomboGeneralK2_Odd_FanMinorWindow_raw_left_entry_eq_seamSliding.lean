-- Prove2me | Theorems.hex_8d.hex_3c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_raw_left_entry_eq_seamSliding
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.raw_left_entry_eq_seamSliding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:12.731423+00:00
-- url     : https://prove2.me/theorems/8d3c95bc-dcc6-429b-b442-f04b034a8bce
-- title:
--   Fan Minor Window: raw left entry eq seam Sliding
-- statement:
--   Every selected left entry, including a nominally masked one, is the
--   full sliding evaluation.  In the masked branch the merge rank itself occurs
--   among the sliding roots.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L219-L268
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L219-L268

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.raw_left_entry_eq_seamSliding (W : FanMinorWindow D)
    (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (v : Fin W.q) (t : Fin W.ell) :
    twoFanCoefficientMatrix D (W.fanRows v) (W.fanCols (Fin.castAdd W.b t)) =
      W.seamSliding v
        (D.s ⟨m - W.ell + (t : Nat), by
          have := W.ell_le
          have := t.isLt
          omega⟩) := by sorry
