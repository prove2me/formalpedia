-- Prove2me | Theorems.hex_ca.hex_14.Thm_N4Code_pairwiseMax_mem
-- name    : N4Code.pairwiseMax_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:56:04.436201+00:00
-- url     : https://prove2.me/theorems/ca140a24-c5bb-4db1-ac3f-0033c325709d
-- title:
--   N4 Code: pairwise Max mem
-- statement:
--   `pairwiseMax` is attained at some pair of distinct rows.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L308-L324
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L308-L324

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.pairwiseMax_mem {n : ℕ} (C : Code n) :
    ∃ i j : Fin 4, i ≠ j ∧ pairwiseMax C = hammingDist (row C i) (row C j) := by sorry
