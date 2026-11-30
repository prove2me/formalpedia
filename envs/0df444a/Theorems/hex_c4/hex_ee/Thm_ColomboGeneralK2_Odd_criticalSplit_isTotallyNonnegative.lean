-- Prove2me | Theorems.hex_c4.hex_ee.Thm_ColomboGeneralK2_Odd_criticalSplit_isTotallyNonnegative
-- name    : ColomboGeneralK2.Odd.criticalSplit_isTotallyNonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:25:57.914771+00:00
-- url     : https://prove2.me/theorems/c4ee5e32-43b4-5b03-b99b-fe7a22066dba
-- title:
--   Odd: critical Split is Totally Nonnegative
-- statement:
--   A square critical split packages the previous minor-wise conclusion as
--   total nonnegativity of the resulting raw matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L110-L116
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L110-L116

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.criticalSplit_isTotallyNonnegative
    {n : Nat} (H B C : Matrix (Fin n) (Fin n) ℝ)
    (hfactor : H = B * C)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C) :
    IsTotallyNonnegative H := by sorry
