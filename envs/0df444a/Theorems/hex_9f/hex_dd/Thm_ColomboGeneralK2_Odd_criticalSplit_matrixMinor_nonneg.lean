-- Prove2me | Theorems.hex_9f.hex_dd.Thm_ColomboGeneralK2_Odd_criticalSplit_matrixMinor_nonneg
-- name    : ColomboGeneralK2.Odd.criticalSplit_matrixMinor_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:51.132073+00:00
-- url     : https://prove2.me/theorems/9fdd0819-c9ed-48c1-94c3-d83421f2feec
-- title:
--   Odd: critical Split matrix Minor nonneg
-- statement:
--   Square form used by the critical split.  The equality `H = B * C` is the
--   explicit algebraic output of the split; total nonnegativity of `H` is a
--   conclusion, not a hypothesis.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L99-L106
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L99-L106

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.criticalSplit_matrixMinor_nonneg
    {n k : Nat} (H B C : Matrix (Fin n) (Fin n) ℝ)
    (hfactor : H = B * C)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C)
    (rows cols : Fin k ↪o Fin n) :
    0 ≤ matrixMinor H rows cols := by sorry
