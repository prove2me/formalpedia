-- Prove2me | Theorems.hex_b9.hex_a5.Thm_N4Code_linear_opt_n3
-- name    : N4Code.linear_opt_n3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:46:53.88872+00:00
-- url     : https://prove2.me/theorems/b9a58b9d-087b-4368-a4ba-06bf501abdf2
-- title:
--   N4 Code: linear opt n3
-- statement:
--   Theorem `thm:linearopt` (Theorem 2), n = 3: C_A, C(1,1,1), C(1,2,0) strictly dominate
--   every other non-equivalent linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10305-L10316
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10305-L10316

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_opt_n3 :
    ∀ D : Code 3, IsLinear D →
      ¬ Equivalent CA D → ¬ Equivalent (linearCode 1 1 1) D → ¬ Equivalent (linearCode 1 2 0) D →
        UniversalStrictBetter CA D ∧
          UniversalStrictBetter (linearCode 1 1 1) D ∧
            UniversalStrictBetter (linearCode 1 2 0) D := by sorry
