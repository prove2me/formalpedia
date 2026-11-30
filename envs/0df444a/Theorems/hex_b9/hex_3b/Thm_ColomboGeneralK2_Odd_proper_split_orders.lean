-- Prove2me | Theorems.hex_b9.hex_3b.Thm_ColomboGeneralK2_Odd_proper_split_orders
-- name    : ColomboGeneralK2.Odd.proper_split_orders
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:06.34704+00:00
-- url     : https://prove2.me/theorems/b93b9271-0350-54ff-a370-8aaef89e9d7b
-- title:
--   Odd: proper split orders
-- statement:
--   The two positive block sizes at a proper split are both strictly below
--   the original order.  These are the exact decreases consumed by the outer
--   strong induction.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L55-L57
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L55-L57

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.proper_split_orders (a b : Nat) :
    a + 1 < (a + 1) + (b + 1) ∧ b + 1 < (a + 1) + (b + 1) := by sorry
