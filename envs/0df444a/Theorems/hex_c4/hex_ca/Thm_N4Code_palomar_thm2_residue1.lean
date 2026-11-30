-- Prove2me | Theorems.hex_c4.hex_ca.Thm_N4Code_palomar_thm2_residue1
-- name    : N4Code.palomar_thm2_residue1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:29.505934+00:00
-- url     : https://prove2.me/theorems/c4ca8eb4-9cab-409a-a0bf-ffb30c771cfc
-- title:
--   N4 Code: palomar thm2 residue1
-- statement:
--   The N4 Code construction uses the palomar thm2 residue1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L44-L54
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L44-L54

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
set_option autoImplicit true

theorem N4Code.palomar_thm2_residue1 {k : ℕ} (hk : k ≥ 1) :
    (∀ D : N4Code.Code (k + 1 + k + k), N4Code.IsLinear D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) k k (by omega)) D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 2) k (k - 1) (by omega)) D →
          N4Code.UniversalStrictBetter (N4Code.linCode (k + 1) k k (by omega)) D) ∧
      (∀ D : N4Code.Code (k + 1 + k + k), N4Code.IsLinear D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) k k (by omega)) D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 2) k (k - 1) (by omega)) D →
          N4Code.UniversalStrictBetter
            (N4Code.linCode (k + 2) k (k - 1) (by omega)) D) := by sorry
