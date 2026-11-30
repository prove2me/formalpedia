-- Prove2me | Theorems.hex_a7.hex_a1.Thm_N4Code_interchange_step_13
-- name    : N4Code.interchange_step_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:33.447278+00:00
-- url     : https://prove2.me/theorems/a7a1378d-2d62-4507-9ccc-fb9e9d18c5da
-- title:
--   N4 Code: interchange step 13
-- statement:
--   Interchange rows 2,4 plus `step_12` reduces |1|+|2|+|4| when |2|,|4|>0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2717-L2737
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2717-L2737

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.interchange_step_13 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (h2 : 0 < count C 2) (h4 : 0 < count C 4) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1,2,3,4,5,6} = n ∧
      count C' 1 + count C' 2 + count C' 4 < count C 1 + count C 2 + count C 4 := by sorry
