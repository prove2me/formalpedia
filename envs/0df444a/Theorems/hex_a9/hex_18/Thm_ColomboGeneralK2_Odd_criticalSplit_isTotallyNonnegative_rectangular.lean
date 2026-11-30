-- Prove2me | Theorems.hex_a9.hex_18.Thm_ColomboGeneralK2_Odd_criticalSplit_isTotallyNonnegative_rectangular
-- name    : ColomboGeneralK2.Odd.criticalSplit_isTotallyNonnegative_rectangular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:41.449859+00:00
-- url     : https://prove2.me/theorems/a918981e-c752-57f8-9e25-8e96aadc4e32
-- title:
--   Odd: critical Split is Totally Nonnegative rectangular
-- statement:
--   The exact rectangular Marsden bridge: an explicitly supplied
--   factorization `H = B * C` and TN certificates for the two factors imply TN
--   of `H`.  In the odd branch the dimensions specialize to
--   `r = c = 2*m` and `n = 3*m-1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L72-L80
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L72-L80

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.criticalSplit_isTotallyNonnegative_rectangular
    {r n c : Nat} (H : Matrix (Fin r) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (hfactor : H = B * C)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C) :
    IsTotallyNonnegative H := by sorry
