-- Prove2me | Theorems.hex_60.hex_ca.Thm_N4Code_swapVal01_idem
-- name    : N4Code.swapVal01_idem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:22.141214+00:00
-- url     : https://prove2.me/theorems/60caf195-d45f-4997-bcf5-fd837a6b2e9c
-- title:
--   N4 Code: swap Val01 idem
-- statement:
--   `swapVal01` is an involution.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1663-L1665
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1663-L1665

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swapVal01_idem (i : ℕ) : swapVal01 (swapVal01 i) = i := by sorry
