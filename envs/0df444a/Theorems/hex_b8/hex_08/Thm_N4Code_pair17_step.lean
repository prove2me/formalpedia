-- Prove2me | Theorems.hex_b8.hex_08.Thm_N4Code_pair17_step
-- name    : N4Code.pair17_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:25.874382+00:00
-- url     : https://prove2.me/theorems/b8080e6b-e4a0-4482-83c3-c0d84b285b8e
-- title:
--   N4 Code: pair17 step
-- statement:
--   One pair-replacement step in Case 2 of the proof of `thm:two` (Theorem 1):
--   when |1|>0 and |7|>0, replace a ⟨1⟩ column by type 3 and a ⟨7⟩ column by type 5,
--   which is never worse (`thm:odd` (Theorem 11), the 2-bit flip), and reduces |7| by one.
--
--   Paper §III-B, Proof of Theorem 1, p. 145, Case 2: "by Theorem 11, there exists a
--   code C₁' with λ_C₁' ≥ λ_C and ∑_{i=1}^6 |i|_{C₁'} = n obtained by replacing,
--   one-by-one, pairs of columns of types ⟨7⟩ and ⟨2^s⟩ (s = 0, 1, 2)".  This lemma
--   is the ⟨1⟩,⟨7⟩ instance (s = 0) of that one-by-one replacement; the ⟨2⟩,⟨7⟩ and
--   ⟨4⟩,⟨7⟩ instances are reduced to it by row interchanges (`swap23` and `swap13`) in
--   `eliminate_type7`, matching the remark after `thm:odd` (Theorem 11).  The strict
--   decrease of |7| makes the descent in `eliminate_type7` terminate.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3692-L3725
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3692-L3725

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.pair17_step {n : ℕ} (C : Code n) (h07 : Columns07 C) (h1 : 0 < count C 1) (h7 : 0 < count C 7) :
    ∃ C' : Code n, UniversalBetter C' C ∧ Columns07 C' ∧ count C' 0 = count C 0 ∧
      count C' 7 = count C 7 - 1 := by sorry
