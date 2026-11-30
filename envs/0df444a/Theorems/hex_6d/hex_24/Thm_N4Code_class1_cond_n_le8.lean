-- Prove2me | Theorems.hex_6d.hex_24.Thm_N4Code_class1_cond_n_le8
-- name    : N4Code.class1_cond_n_le8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:28.551788+00:00
-- url     : https://prove2.me/theorems/6d24d30f-a06b-495f-8349-0626fac3e78c
-- title:
--   N4 Code: class1 cond n le8
-- statement:
--   The `thm:condition_optimalcode` (Theorem 4) hypothesis holds for n ≤ 8: a Class-I
--   code with |1| ≥ 3 has |3|+|5|+|6| = n − |1| ≤ 5, hence
--   min{|3|,|5|,|6|} ≤ 1, so `thm:301` (Theorem 17) (`class1_min`) applies.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L29-L49
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L29-L49

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.class1_cond_n_le8 {n : ℕ} (hn8 : n ≤ 8) (C : Code n)
    (h : ClassI C) (h1 : 3 ≤ count C 1) (t : Fin n) (ht : C t = col1) :
    UniversalBetter (replaceColumn C t (argminType C)) C := by sorry
