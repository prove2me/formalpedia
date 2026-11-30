-- Prove2me | Theorems.hex_7e.hex_0d.Thm_ColomboGeneralK2_Odd_criticalSplit_marsden_factorization
-- name    : ColomboGeneralK2.Odd.criticalSplit_marsden_factorization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:27.890437+00:00
-- url     : https://prove2.me/theorems/7e0dc7b1-9591-5eeb-839a-5311e474d7ee
-- title:
--   Odd: critical Split marsden factorization
-- statement:
--   The exact scalar-one Marsden factorization `H = B * C` with the raw paper
--   coefficient matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L87-L103
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMarsdenFactorization.lean#L87-L103

import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.criticalSplit_marsden_factorization {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (x : Fin (2 * m) → ℝ)
    (hinside : SamplesInsideAnchors D x) :
    splitMatrix (m - 2) x D.s D.u =
      bsplineCollocation D x * twoFanCoefficientMatrix D := by sorry
