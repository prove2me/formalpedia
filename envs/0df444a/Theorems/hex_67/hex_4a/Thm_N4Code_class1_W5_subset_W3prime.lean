-- Prove2me | Theorems.hex_67.hex_4a.Thm_N4Code_class1_W5_subset_W3prime
-- name    : N4Code.class1_W5_subset_W3prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:45:42.18515+00:00
-- url     : https://prove2.me/theorems/674aa634-284c-50e6-85f6-ce015b14c0e8
-- title:
--   N4 Code: class1 W5 subset W3prime
-- statement:
--   Step 5 of `W5 ⊆ W3'`: assemble the seven `W3'` conditions to prove
--   `W5 ⊆ W3'` (the paper writes this as `W5 ⊂ W3'`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1076-L1090
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1076-L1090

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_W5_subset_W3prime {n : ℕ} (C : Code n) (d w3 w6 : ℕ)
    (hle : count C 3 ≤ count C 6) (hW5 : W5mem C d w3 w6) :
    W3primeMem C d w3 w6 := by sorry
