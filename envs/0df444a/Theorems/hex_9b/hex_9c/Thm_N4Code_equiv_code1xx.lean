-- Prove2me | Theorems.hex_9b.hex_9c.Thm_N4Code_equiv_code1xx
-- name    : N4Code.equiv_code1xx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:17.583595+00:00
-- url     : https://prove2.me/theorems/9b9c3fec-7545-42b0-8e2d-e6190608c59f
-- title:
--   N4 Code: equiv code1xx
-- statement:
--   A code with one type-1 column and two type-X columns is a column
--   permutation of the canonical (1,X,X) code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L864-L912
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L864-L912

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

theorem N4Code.equiv_code1xx (C : Code 3) (colX : Column) (t1 tu tv : Fin 3)
    (hC1 : C t1 = col1) (hCu : C tu = colX) (hCv : C tv = colX)
    (hall : ∀ t : Fin 3, C t = col1 ∨ C t = colX)
    (huniq1 : ∀ u : Fin 3, C u = col1 → u = t1)
    (huniqX : ∀ u : Fin 3, C u = colX → u = tu ∨ u = tv)
    (ht1u : t1 ≠ tu) (ht1v : t1 ≠ tv) (htuv : tu ≠ tv) :
    Equivalent C (code1xx colX) := by sorry
