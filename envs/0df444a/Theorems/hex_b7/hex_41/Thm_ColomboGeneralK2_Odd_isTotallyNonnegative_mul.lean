-- Prove2me | Theorems.hex_b7.hex_41.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_mul
-- name    : ColomboGeneralK2.Odd.isTotallyNonnegative_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:42.325226+00:00
-- url     : https://prove2.me/theorems/b7412f5d-98f6-575d-b938-5ec846f3bc07
-- title:
--   Odd: is Totally Nonnegative mul
-- statement:
--   Total nonnegativity is closed under a rectangular matrix product.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L60-L66
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L60-L66

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.isTotallyNonnegative_mul
    {r n c : Nat} (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C) :
    IsTotallyNonnegative (B * C) := by sorry
