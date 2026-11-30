-- Prove2me | Theorems.hex_81.hex_01.Thm_N4Code_palomar_thm2_residue0
-- name    : N4Code.palomar_thm2_residue0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:28.493253+00:00
-- url     : https://prove2.me/theorems/81017bac-4df1-52b5-96de-7a864364fcdd
-- title:
--   N4 Code: palomar thm2 residue0
-- statement:
--   The N4 Code construction uses the palomar thm2 residue0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L31-L42
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L31-L42

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
set_option autoImplicit true

theorem N4Code.palomar_thm2_residue0 {k : ℕ} (hk : k ≥ 2) :
    (∀ D : N4Code.Code (k + 1 + k + (k - 1)), N4Code.IsLinear D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) k (k - 1) (by omega)) D →
          N4Code.UniversalStrictBetter
            (N4Code.linCode (k + 1) (k + 1) (k - 2) (by omega)) D) ∧
      (∀ D : N4Code.Code (k + 1 + k + (k - 1)), N4Code.IsLinear D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) k (k - 1) (by omega)) D →
          N4Code.UniversalStrictBetter
            (N4Code.linCode (k + 1) k (k - 1) (by omega)) D) := by sorry
