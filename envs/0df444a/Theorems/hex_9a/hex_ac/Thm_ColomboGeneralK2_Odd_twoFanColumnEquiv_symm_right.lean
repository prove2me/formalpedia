-- Prove2me | Theorems.hex_9a.hex_ac.Thm_ColomboGeneralK2_Odd_twoFanColumnEquiv_symm_right
-- name    : ColomboGeneralK2.Odd.twoFanColumnEquiv_symm_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:27.799403+00:00
-- url     : https://prove2.me/theorems/9aac34a0-0ef7-521f-81f4-6b05b9a5877e
-- title:
--   Odd: two Fan Column Equiv symm right
-- statement:
--   The two column enumerations agree on the right block.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L30-L33
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L30-L33

import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.twoFanColumnEquiv_symm_right {m : Nat} (j : Fin m) :
    (groupedColumnEquiv m).symm (twoFanColumnEquiv m (Sum.inr j)) = Sum.inr j := by sorry
