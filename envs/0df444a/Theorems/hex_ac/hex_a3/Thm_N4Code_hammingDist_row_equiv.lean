-- Prove2me | Theorems.hex_ac.hex_a3.Thm_N4Code_hammingDist_row_equiv
-- name    : N4Code.hammingDist_row_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:43:25.359557+00:00
-- url     : https://prove2.me/theorems/aca3c12a-7c3b-57fe-b3ac-1979a5361fcc
-- title:
--   N4 Code: hamming Dist row equiv
-- statement:
--   The pairwise row distances are preserved by equivalence: the row
--   permutation `ρ` relabels the rows and the column flips cancel.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L212-L233
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L212-L233

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.hammingDist_row_equiv {n : ℕ} {C C' : Code n} (h : Equivalent C C') :
    ∃ ρ : Equiv (Fin 4) (Fin 4), ∀ i j : Fin 4,
      hammingDist (row C' i) (row C' j) = hammingDist (row C (ρ i)) (row C (ρ j)) := by sorry
