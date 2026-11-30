-- Prove2me | Theorems.hex_97.hex_2d.Thm_N4Code_palomar_thm4
-- name    : N4Code.palomar_thm4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:35.112159+00:00
-- url     : https://prove2.me/theorems/972df21d-ec89-4d81-8603-66367a537671
-- title:
--   N4 Code: palomar thm4
-- statement:
--   The N4 Code construction uses the palomar thm4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L62-L69
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L62-L69

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
set_option autoImplicit true

theorem N4Code.palomar_thm4 (n : ℕ) (hn : n > 3)
    (hcond : ∀ C : N4Code.Code n, N4Code.ClassI C → N4Code.count C 1 ≥ 3 →
      ∀ t : Fin n, C t = N4Code.col1 →
        N4Code.UniversalBetter (N4Code.replaceColumn C t (N4Code.argminType C)) C) :
    ∀ C : N4Code.Code n,
      (∀ C' : N4Code.Code n, N4Code.Equivalent C C' → ¬ N4Code.IsLinear C') →
        ∃ D : N4Code.Code n, N4Code.UniversalStrictBetter D C := by sorry
