-- Prove2me | Theorems.hex_8c.hex_c1.Thm_N4Code_count_swap12Code_six
-- name    : N4Code.count_swap12Code_six
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:19:01.976899+00:00
-- url     : https://prove2.me/theorems/8cc13220-db71-5fd7-ba19-cc319c4b4073
-- title:
--   N4 Code: count swap12 Code six
-- statement:
--   `swap12` fixes type-6 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L985-L990
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L985-L990

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_swap12Code_six {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap12Code C) 6 = count C 6 := by sorry
