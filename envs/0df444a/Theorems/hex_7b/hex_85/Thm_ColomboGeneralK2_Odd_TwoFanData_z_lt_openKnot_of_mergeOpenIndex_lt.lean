-- Prove2me | Theorems.hex_7b.hex_85.Thm_ColomboGeneralK2_Odd_TwoFanData_z_lt_openKnot_of_mergeOpenIndex_lt
-- name    : ColomboGeneralK2.Odd.TwoFanData.z_lt_openKnot_of_mergeOpenIndex_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:12.851205+00:00
-- url     : https://prove2.me/theorems/7b852db0-a92e-5fb4-b1b8-489a122ffc9a
-- title:
--   Two Fan Data: z lt open Knot of merge Open Index lt
-- statement:
--   Every open-vector entry strictly after a merged knot is larger than that
--   knot, including entries in the repeated right-anchor block.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L68-L81
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L68-L81

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanData.z_lt_openKnot_of_mergeOpenIndex_lt
    (q : Fin (2 * m)) (i : Fin (4 * m - 2))
    (hi : m - 1 + (q : Nat) < (i : Nat)) :
    D.z q < D.openKnot i := by sorry
