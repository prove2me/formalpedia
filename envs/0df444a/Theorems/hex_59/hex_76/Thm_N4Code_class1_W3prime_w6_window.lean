-- Prove2me | Theorems.hex_59.hex_76.Thm_N4Code_class1_W3prime_w6_window
-- name    : N4Code.class1_W3prime_w6_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:40:22.170569+00:00
-- url     : https://prove2.me/theorems/59765f0f-1e28-569c-832f-df8862654f14
-- title:
--   N4 Code: class1 W3prime w6 window
-- statement:
--   Step 2 of `W5 ⊆ W3'`: for `(w3,w6) ∈ W5`, isolate the `w6` window
--   `(|6|-|3|)/2 + 1 ≤ w6 ≤ (|3|+|6|)/2 - 1` (division-free), using `eq:5yc3`,
--   `eq:5yc5` and `w3 ≤ |3|`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1051-L1056
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1051-L1056

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_W3prime_w6_window {n : ℕ} (C : Code n) (w3 w6 : ℕ)
    (hsum : count C 3 + count C 6 + 2 ≤ 2 * (w3 + w6))
    (hdiff : 2 * w6 + count C 3 + 2 ≤ 2 * w3 + count C 6)
    (hw3le : w3 ≤ count C 3) :
    count C 6 + 2 ≤ count C 3 + 2 * w6 ∧ 2 * w6 + 2 ≤ count C 3 + count C 6 := by sorry
