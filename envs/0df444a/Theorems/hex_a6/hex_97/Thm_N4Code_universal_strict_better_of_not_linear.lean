-- Prove2me | Theorems.hex_a6.hex_97.Thm_N4Code_universal_strict_better_of_not_linear
-- name    : N4Code.universal_strict_better_of_not_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:25:54.955426+00:00
-- url     : https://prove2.me/theorems/a697c92a-3eda-55fc-9b65-1b7977dc0503
-- title:
--   N4 Code: universal strict better of not linear
-- statement:
--   Theorem `thm:condition_optimalcode` (Theorem 4): under the stated Class-I condition,
--   if `C` is not equivalent to a linear code, then some code is universally strictly better
--   than `C`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2218-L2230
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2218-L2230

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.universal_strict_better_of_not_linear (n : ℕ) (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 →
      ∀ t : Fin n, C t = col1 →
        UniversalBetter (replaceColumn C t (argminType C)) C) :
    ∀ C : Code n,
      (∀ C' : Code n, Equivalent C C' → ¬ IsLinear C') →
        ∃ D : Code n, UniversalStrictBetter D C := by sorry
