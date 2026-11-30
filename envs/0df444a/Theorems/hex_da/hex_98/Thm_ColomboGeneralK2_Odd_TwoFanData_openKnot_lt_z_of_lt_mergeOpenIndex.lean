-- Prove2me | Theorems.hex_da.hex_98.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_lt_z_of_lt_mergeOpenIndex
-- name    : ColomboGeneralK2.Odd.TwoFanData.openKnot_lt_z_of_lt_mergeOpenIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:22.027894+00:00
-- url     : https://prove2.me/theorems/da98e656-891e-4030-9f9c-b8bf545b07f3
-- title:
--   Two Fan Data: open Knot lt z of lt merge Open Index
-- statement:
--   Every open-vector entry strictly before a merged knot is smaller than
--   that knot, including entries in the repeated left-anchor block.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L49-L64
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L49-L64

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanData.openKnot_lt_z_of_lt_mergeOpenIndex
    (i : Fin (4 * m - 2)) (q : Fin (2 * m))
    (hi : (i : Nat) < m - 1 + (q : Nat)) :
    D.openKnot i < D.z q := by sorry
