-- Prove2me | Theorems.hex_b8.hex_f0.Thm_N4Code_palomar_thm2_residue2
-- name    : N4Code.palomar_thm2_residue2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:25.587325+00:00
-- url     : https://prove2.me/theorems/b8f0da26-5a2e-5f4e-bab1-e1425e091c76
-- title:
--   N4 Code: palomar thm2 residue2
-- statement:
--   The N4 Code construction uses the palomar thm2 residue2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L16-L20
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L16-L20

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
set_option autoImplicit true

theorem N4Code.palomar_thm2_residue2 {k : ℕ} (hk : k ≥ 1) :
    ∀ D : N4Code.Code (k + k + (k - 1)), N4Code.IsLinear D →
      ¬ N4Code.Equivalent (N4Code.linearCode k k (k - 1)) D →
        N4Code.UniversalStrictBetter (N4Code.linearCode k k (k - 1)) D := by sorry
