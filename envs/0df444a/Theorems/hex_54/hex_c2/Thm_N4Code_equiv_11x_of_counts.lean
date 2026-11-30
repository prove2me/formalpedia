-- Prove2me | Theorems.hex_54.hex_c2.Thm_N4Code_equiv_11x_of_counts
-- name    : N4Code.equiv_11x_of_counts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:56.713997+00:00
-- url     : https://prove2.me/theorems/54c23e1f-0074-5021-8037-feaeac7c7947
-- title:
--   N4 Code: equiv 11x of counts
-- statement:
--   The N4 Code construction uses the equiv 11x of counts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1538-L1624
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1538-L1624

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

theorem N4Code.equiv_11x_of_counts (C : Code 3) (colX : Column) (i : ℕ)
    (hci : ∀ c : Column, colVal c = i → c = colX)
    (hcolX : colVal colX = i) (hne_i_1 : i ≠ 1)
    (h1 : count C 1 = 2) (hX : count C i = 1)
    (htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = i) :
    Equivalent C (code11x colX) := by sorry
