-- Prove2me | Theorems.hex_8f.hex_0d.Thm_N4Code_equivalent_linear_of_no_universal_strict_better
-- name    : N4Code.equivalent_linear_of_no_universal_strict_better
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:57.980307+00:00
-- url     : https://prove2.me/theorems/8f0db85e-196b-49fe-baed-4b95b6bc3aab
-- title:
--   N4 Code: equivalent linear of no universal strict better
-- statement:
--   Under the `thm:condition_optimalcode` (Theorem 4) hypothesis, if no code is universally
--   strictly better than `C`, then `C` is equivalent to a linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2193-L2213
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2193-L2213

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.equivalent_linear_of_no_universal_strict_better (n : ℕ) (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 →
      ∀ t : Fin n, C t = col1 →
        UniversalBetter (replaceColumn C t (argminType C)) C)
    (C : Code n)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧ IsLinear C' := by sorry
