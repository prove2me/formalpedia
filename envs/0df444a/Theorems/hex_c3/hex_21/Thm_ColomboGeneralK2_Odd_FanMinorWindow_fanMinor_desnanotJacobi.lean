-- Prove2me | Theorems.hex_c3.hex_21.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_desnanotJacobi
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_desnanotJacobi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:20.858224+00:00
-- url     : https://prove2.me/theorems/c321966b-f27f-4e61-9905-bbf4a331b6af
-- title:
--   Fan Minor Window: fan Minor desnanot Jacobi
-- statement:
--   Desnanot--Jacobi for the canonical five-neighbourhood of every genuine
--   two-sided fan window.  No nonvanishing, positivity, total-nonnegativity, or
--   target identity is assumed.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindowDJ.lean#L431-L734
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindowDJ.lean#L431-L734

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open Matrix Polynomial
open ColomboGeneralK2.OddDesnanotJacobi
open ColomboGeneralK2.OddPlucker
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_desnanotJacobi (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) :
    W.fanMinor * (W.mid hell hb).fanMinor =
      (W.tl hb).fanMinor * (W.br hell).fanMinor -
        (W.tr hell).fanMinor * (W.bl hb).fanMinor := by sorry
