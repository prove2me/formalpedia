-- Prove2me | Theorems.hex_6b.hex_f6.Thm_N4Code_universal_strict_better_of_not_class
-- name    : N4Code.universal_strict_better_of_not_class
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:28.069969+00:00
-- url     : https://prove2.me/theorems/6bf64627-9ff7-4c5e-9c63-8276508d8070
-- title:
--   N4 Code: universal strict better of not class
-- statement:
--   Theorem `thm:nbig3` (Theorem 3): if `C` is not equivalent to a linear, Class-I, or
--   Class-II code, then some code is universally strictly better than `C`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2166-L2174
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2166-L2174

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.universal_strict_better_of_not_class (n : ℕ) (hn : n > 3) (C : Code n)
    (hnot : ∀ C' : Code n, Equivalent C C' →
      ¬ (IsLinear C' ∨ ClassI C' ∨ ClassII C')) :
    ∃ D : Code n, UniversalStrictBetter D C := by sorry
