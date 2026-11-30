-- Prove2me | Theorems.hex_c7.hex_7e.Thm_ColomboGeneralK2_Odd_FanMinorWindow_raw_right_entry_eq_seamSliding
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.raw_right_entry_eq_seamSliding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:10.820231+00:00
-- url     : https://prove2.me/theorems/c77e5c12-fb18-4d7f-9293-11336f54789e
-- title:
--   Fan Minor Window: raw right entry eq seam Sliding
-- statement:
--   Every selected right entry is `(-1)^(m-2)` times the full sliding
--   evaluation.  The masked branch again vanishes because its merge rank is a
--   literal sliding root.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L273-L332
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L273-L332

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.raw_right_entry_eq_seamSliding (W : FanMinorWindow D)
    (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (v : Fin W.q) (t : Fin W.b) :
    twoFanCoefficientMatrix D (W.fanRows v) (W.fanCols (Fin.natAdd W.ell t)) =
      (-1 : ℝ) ^ (m - 2) * W.seamSliding v
        (D.u ⟨W.c + (t : Nat), by
          have := W.cb_le
          have := t.isLt
          omega⟩) := by sorry
