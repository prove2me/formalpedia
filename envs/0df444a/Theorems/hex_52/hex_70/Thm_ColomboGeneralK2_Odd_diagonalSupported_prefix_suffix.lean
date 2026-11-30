-- Prove2me | Theorems.hex_52.hex_70.Thm_ColomboGeneralK2_Odd_diagonalSupported_prefix_suffix
-- name    : ColomboGeneralK2.Odd.diagonalSupported_prefix_suffix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:21.334082+00:00
-- url     : https://prove2.me/theorems/52701b94-144f-48de-b925-331d36ac4a85
-- title:
--   Odd: diagonal Supported prefix suffix
-- statement:
--   Both exact factors in the northeast-shadow split retain supported
--   increasing diagonals.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L154-L161
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L154-L161

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.diagonalSupported_prefix_suffix
    {r c a b : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    {S : MonotoneColumnIntervalSupport A}
    {rows : Fin (a + b) ↪o Fin r} {cols : Fin (a + b) ↪o Fin c}
    (hsupp : DiagonalSupported S rows cols) :
    DiagonalSupported S (prefixOrderEmb rows) (prefixOrderEmb cols) ∧
      DiagonalSupported S (suffixOrderEmb rows) (suffixOrderEmb cols) := by sorry
