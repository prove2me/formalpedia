-- Prove2me | Theorems.hex_74.hex_23.Thm_N4Code_classI_not_optimal_under_cond
-- name    : N4Code.classI_not_optimal_under_cond
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:23.534305+00:00
-- url     : https://prove2.me/theorems/74233e64-a962-4373-8a01-3f0a986705bd
-- title:
--   N4 Code: class I not optimal under cond
-- statement:
--   Under the `thm:condition_optimalcode` (Theorem 4) hypothesis, no Class-I code with
--   n > 3 is optimal (the descent to |1| = 1 followed by `thm:11` (Theorem 16) / the
--   duplicate-row strict improvements yields a strictly better code).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2109-L2120
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2109-L2120

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.classI_not_optimal_under_cond {n : ℕ} (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 → ∀ t : Fin n, C t = col1 →
      UniversalBetter (replaceColumn C t (argminType C)) C)
    {C : Code n} (h : ClassI C)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) : False := by sorry
