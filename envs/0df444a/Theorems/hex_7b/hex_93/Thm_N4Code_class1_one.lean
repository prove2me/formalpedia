-- Prove2me | Theorems.hex_7b.hex_93.Thm_N4Code_class1_one
-- name    : N4Code.class1_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:05.161321+00:00
-- url     : https://prove2.me/theorems/7b93ee0a-b8a6-4b66-a147-9ea668893cdf
-- title:
--   N4 Code: class1 one
-- statement:
--   Theorem `thm:11` (Theorem 16): Class-I code with |1| = 1; replacing the type-1 column by
--   the argmin type is strictly better unless n = 3, where it is equal.  The
--   α³/α⁵ binomial closed forms, the cumulative-sum domination (`class1_psi_*`),
--   and the argmin case split (col3 via `class1_one_col3_strict*`, col5 via the
--   `swap12` equivalence `class1_one_col5_strict`, col6 via the 3↔6 equivalence
--   `class1_one_col6_strict`) are all proved.  The `DistinctRows` hypothesis rules
--   out duplicate-codeword codes, for which the paper's n = 3 equality is not
--   literally true; see `CompanionNote.tex` §Discrepancies.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6828-L6881
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6828-L6881

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_one {n : ℕ} (C : Code n) (t : Fin n) (hdist : DistinctRows C) (h : ClassI C)
    (h1 : count C 1 = 1) (h0 : C t = col1) :
    let C' := replaceColumn C t (argminType C)
    (n ≠ 3 → UniversalStrictBetter C' C) ∧ (n = 3 → UniversalEqual C' C) := by sorry
