-- Prove2me | Theorems.hex_82.hex_c3.Thm_N4Code_classI_count1_duplicate_cases
-- name    : N4Code.classI_count1_duplicate_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:06.572824+00:00
-- url     : https://prove2.me/theorems/82c3a6a2-8280-4798-8d87-e8a52ee6cef4
-- title:
--   N4 Code: class I count1 duplicate cases
-- statement:
--   A Class-I code with |1| = 1 whose rows are not distinct has one of the
--   three count profiles (|5|=|6|=0), (|3|=|6|=0), (|3|=|5|=0).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1535-L1600
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1535-L1600

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.classI_count1_duplicate_cases {n : ℕ} {C : Code n} (h : ClassI C) (h1 : count C 1 = 1)
    (hnd : ¬ DistinctRows C) :
    (count C 5 = 0 ∧ count C 6 = 0) ∨ (count C 3 = 0 ∧ count C 6 = 0) ∨
      (count C 3 = 0 ∧ count C 5 = 0) := by sorry
