-- Prove2me | Theorems.hex_ca.hex_1e.Thm_N4Code_class1_W3prime_arith
-- name    : N4Code.class1_W3prime_arith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:57.812062+00:00
-- url     : https://prove2.me/theorems/ca1e2a36-47b8-411b-b54e-499f65470245
-- title:
--   N4 Code: class1 W3prime arith
-- statement:
--   Step 1 of `W5 ⊆ W3'`: from `|3| ≤ |6|`, the paper's two preliminary facts
--   `(|3|-|6|)/2 ≤ 0` and `(|3|+|6|)/2 ≥ |3|`, stated with divisions cleared.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1044-L1046
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1044-L1046

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_W3prime_arith {n : ℕ} (C : Code n) (hle : count C 3 ≤ count C 6) :
    count C 3 ≤ count C 6 ∧ 2 * count C 3 ≤ count C 3 + count C 6 := by sorry
