-- Prove2me | Theorems.hex_87.hex_19.Thm_N4Code_col_of_count_one
-- name    : N4Code.col_of_count_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:44.826436+00:00
-- url     : https://prove2.me/theorems/87191c82-22b9-4930-9cc5-c7392bc43a43
-- title:
--   N4 Code: col of count one
-- statement:
--   The N4 Code construction uses the col of count one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L351-L357
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L351-L357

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

theorem N4Code.col_of_count_one {n : ℕ} {C : Code n} (t0 : Fin n)
    (ht0 : C t0 = col0) (h1 : count C 0 = 1) :
    ∀ u : Fin n, C u = col0 → u = t0 := by sorry
