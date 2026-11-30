-- Prove2me | Theorems.hex_d9.hex_24.Thm_N4Code_palomar_thm2_n3
-- name    : N4Code.palomar_thm2_n3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:29.47937+00:00
-- url     : https://prove2.me/theorems/d924b8d0-9684-5c2a-8e1d-cc90d5901f41
-- title:
--   N4 Code: palomar thm2 n3
-- statement:
--   The N4 Code construction uses the palomar thm2 n3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L22-L29
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L22-L29

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
set_option autoImplicit true

theorem N4Code.palomar_thm2_n3 :
    ∀ D : N4Code.Code 3, N4Code.IsLinear D →
      ¬ N4Code.Equivalent N4Code.CA D → ¬ N4Code.Equivalent (N4Code.linearCode 1 1 1) D →
      ¬ N4Code.Equivalent (N4Code.linearCode 1 2 0) D →
        N4Code.UniversalStrictBetter N4Code.CA D ∧
          N4Code.UniversalStrictBetter (N4Code.linearCode 1 1 1) D ∧
            N4Code.UniversalStrictBetter (N4Code.linearCode 1 2 0) D := by sorry
