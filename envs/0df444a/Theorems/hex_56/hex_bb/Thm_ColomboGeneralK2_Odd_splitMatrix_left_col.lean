-- Prove2me | Theorems.hex_56.hex_bb.Thm_ColomboGeneralK2_Odd_splitMatrix_left_col
-- name    : ColomboGeneralK2.Odd.splitMatrix_left_col
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:26.841631+00:00
-- url     : https://prove2.me/theorems/56bb4383-93a0-58c1-ab3a-97be87d58afe
-- title:
--   Odd: split Matrix left col
-- statement:
--   Left column of the split matrix against the left coefficient column.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L36-L58
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L36-L58

import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.splitMatrix_left_col {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (x : Fin (2 * m) → ℝ) (hinside : SamplesInsideAnchors D x)
    (row : Fin (2 * m)) (j : Fin m) :
    splitMatrix (m - 2) x D.s D.u row (twoFanColumnEquiv m (Sum.inl j)) =
      (bsplineCollocation D x * twoFanCoefficientMatrix D) row
        (twoFanColumnEquiv m (Sum.inl j)) := by sorry
