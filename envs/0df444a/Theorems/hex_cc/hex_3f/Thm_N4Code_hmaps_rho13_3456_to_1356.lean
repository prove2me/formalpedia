-- Prove2me | Theorems.hex_cc.hex_3f.Thm_N4Code_hmaps_rho13_3456_to_1356
-- name    : N4Code.hmaps_rho13_3456_to_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:25.982245+00:00
-- url     : https://prove2.me/theorems/cc3ff9c6-2d5c-454e-b1fa-5144a98c6607
-- title:
--   N4 Code: hmaps rho13 3456 to 1356
-- statement:
--   `rho13` maps types {3,4,5,6} into {1,3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2667-L2670
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2667-L2670

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hmaps_rho13_3456_to_1356 (v : ℕ) (hv : v ∈ ({3,4,5,6} : Finset ℕ)) :
    colVal (rowPermute rho13 (colOfNat v)) ∈ ({1,3,5,6} : Finset ℕ) := by sorry
