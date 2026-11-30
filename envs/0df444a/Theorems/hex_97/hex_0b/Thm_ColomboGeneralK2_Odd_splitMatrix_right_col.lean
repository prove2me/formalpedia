-- Prove2me | Theorems.hex_97.hex_0b.Thm_ColomboGeneralK2_Odd_splitMatrix_right_col
-- name    : ColomboGeneralK2.Odd.splitMatrix_right_col
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:36.001889+00:00
-- url     : https://prove2.me/theorems/970ba86b-360c-4fdd-876f-74dab8e57239
-- title:
--   Odd: split Matrix right col
-- statement:
--   Right column of the split matrix against the right coefficient column.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L61-L83
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L61-L83

import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.splitMatrix_right_col {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (x : Fin (2 * m) → ℝ) (hinside : SamplesInsideAnchors D x)
    (row : Fin (2 * m)) (j : Fin m) :
    splitMatrix (m - 2) x D.s D.u row (twoFanColumnEquiv m (Sum.inr j)) =
      (bsplineCollocation D x * twoFanCoefficientMatrix D) row
        (twoFanColumnEquiv m (Sum.inr j)) := by sorry
