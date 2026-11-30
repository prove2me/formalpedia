-- Prove2me | Theorems.hex_51.hex_dc.Thm_N4Code_equivalent_class_of_no_universal_strict_better
-- name    : N4Code.equivalent_class_of_no_universal_strict_better
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:24:33.589029+00:00
-- url     : https://prove2.me/theorems/51dc8ae8-6197-5269-b2e6-4d2ca298563d
-- title:
--   N4 Code: equivalent class of no universal strict better
-- statement:
--   Contrapositive of Theorem `thm:nbig3` (Theorem 3), `universal_strict_better_of_not_class`:
--   if no code is universally strictly better than `C`, then `C` is equivalent to a linear,
--   Class-I, or Class-II code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2125-L2162
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2125-L2162

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.equivalent_class_of_no_universal_strict_better (n : ℕ) (hn : n > 3) (C : Code n)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧
      (IsLinear C' ∨ ClassI C' ∨ ClassII C') := by sorry
