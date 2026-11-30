-- Prove2me | Theorems.hex_c7.hex_7c.Thm_ColomboGeneralK2_Odd_matrixMinor_mul_cauchyBinet
-- name    : ColomboGeneralK2.Odd.matrixMinor_mul_cauchyBinet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:42.176585+00:00
-- url     : https://prove2.me/theorems/c77c3770-0dba-580c-80da-1039b5a7a518
-- title:
--   Odd: matrix Minor mul cauchy Binet
-- statement:
--   Cauchy--Binet written directly for an arbitrary selected minor of a
--   rectangular product.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L34-L43
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L34-L43

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_mul_cauchyBinet
    {r n c k : Nat} (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c) :
    matrixMinor (B * C) rows cols =
      ∑ middle : Fin k ↪o Fin n,
        matrixMinor B rows middle * matrixMinor C middle cols := by sorry
