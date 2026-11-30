-- Prove2me | Theorems.hex_a9.hex_1d.Thm_N4Code_hmaps_swap13_0_to_0
-- name    : N4Code.hmaps_swap13_0_to_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:01.746917+00:00
-- url     : https://prove2.me/theorems/a91dc13f-5ba9-4cd4-acb6-6950de3413e6
-- title:
--   N4 Code: hmaps swap13 0 to 0
-- statement:
--   The N4 Code construction uses the hmaps swap13 0 to 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3588-L3591
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3588-L3591

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hmaps_swap13_0_to_0 (v : ℕ) (hv : v ∈ ({1,2,3,4,5,6,7} : Finset ℕ)) :
    colVal (rowPermute swap13 (colOfNat v)) = 0 ↔ v = 0 := by sorry
