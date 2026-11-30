-- Prove2me | Theorems.hex_9f.hex_d1.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_pos_of_diagonalSupported_large
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_pos_of_diagonalSupported_large
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:54:24.859008+00:00
-- url     : https://prove2.me/theorems/9fd1eda7-f94d-56d9-a7d5-4d931afb9c61
-- title:
--   Fan Minor Window: fan Minor pos of diagonal Supported large
-- statement:
--   Every diagonally supported genuine two-sided seam of order at least `m`
--   has positive raw fan minor.  The proof is strong induction on the order.  At
--   each step width one forces the supported row block onto one of the two seam
--   endpoints, where one cross minor vanishes and Desnanot--Jacobi reduces to a
--   positive quotient without introducing any nonvanishing assumption.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L599-L675
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L599-L675

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_pos_of_diagonalSupported_large (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : m ≤ W.q)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) : 0 < W.fanMinor := by sorry
