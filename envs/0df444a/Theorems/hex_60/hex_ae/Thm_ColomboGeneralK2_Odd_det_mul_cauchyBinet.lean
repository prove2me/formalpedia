-- Prove2me | Theorems.hex_60.hex_ae.Thm_ColomboGeneralK2_Odd_det_mul_cauchyBinet
-- name    : ColomboGeneralK2.Odd.det_mul_cauchyBinet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:29.35707+00:00
-- url     : https://prove2.me/theorems/60ae7e88-eed0-5211-b73c-df7a24688bd0
-- title:
--   Odd: det mul cauchy Binet
-- statement:
--   The determinant of a rectangular product via the maximal-minor
--   Cauchy--Binet formula in the natural orders.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalTieFree.lean#L23-L29
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalTieFree.lean#L23-L29

import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_01.hex_d3.Def_ColomboGeneralK2_OddCriticalTieFree
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.det_mul_cauchyBinet {r n : Nat} (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin r) ℝ) :
    (B * C).det =
      ∑ e : Fin r ↪o Fin n,
        matrixMinor B (OrderEmbedding.id _) e * matrixMinor C e (OrderEmbedding.id _) := by sorry
