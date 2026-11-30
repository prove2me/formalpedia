-- Prove2me | Theorems.hex_b8.hex_28.Thm_N4Code_weight04Count_equiv
-- name    : N4Code.weight04Count_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:57:12.569085+00:00
-- url     : https://prove2.me/theorems/b828a322-aedb-4706-90f9-473bf80f1b9e
-- title:
--   N4 Code: weight04 Count equiv
-- statement:
--   The weight-0/4 count is invariant under equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L572-L610
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L572-L610

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.weight04Count_equiv {n : ℕ} {C C' : Code n} (h : Equivalent C C') :
    weight04Count C = weight04Count C' := by sorry
