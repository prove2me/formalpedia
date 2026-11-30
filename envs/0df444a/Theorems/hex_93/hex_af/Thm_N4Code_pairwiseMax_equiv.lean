-- Prove2me | Theorems.hex_93.hex_af.Thm_N4Code_pairwiseMax_equiv
-- name    : N4Code.pairwiseMax_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:38.909187+00:00
-- url     : https://prove2.me/theorems/93afa6ee-4c4e-52fa-86a1-58485e90266b
-- title:
--   N4 Code: pairwise Max equiv
-- statement:
--   `pairwiseMax` is invariant under equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L327-L346
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L327-L346

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.pairwiseMax_equiv {n : ℕ} {C C' : Code n} (h : Equivalent C C') :
    pairwiseMax C = pairwiseMax C' := by sorry
