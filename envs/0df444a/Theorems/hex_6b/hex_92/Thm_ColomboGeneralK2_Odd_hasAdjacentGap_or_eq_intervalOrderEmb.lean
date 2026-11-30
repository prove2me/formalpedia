-- Prove2me | Theorems.hex_6b.hex_92.Thm_ColomboGeneralK2_Odd_hasAdjacentGap_or_eq_intervalOrderEmb
-- name    : ColomboGeneralK2.Odd.hasAdjacentGap_or_eq_intervalOrderEmb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:30:42.726133+00:00
-- url     : https://prove2.me/theorems/6b92198a-2ff5-461e-9f55-b7ebe2cf4fdd
-- title:
--   Odd: has Adjacent Gap or eq interval Order Emb
-- statement:
--   Exact dichotomy used by the inner dispersion induction: a nonempty
--   increasing selection is consecutive or exposes an adjacent gap.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1185-L1192
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1185-L1192

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.hasAdjacentGap_or_eq_intervalOrderEmb {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) :
    HasAdjacentGap e ∨
      ∃ (start : Nat) (h : start + (k + 1) ≤ n),
        e = intervalOrderEmb start h := by sorry
