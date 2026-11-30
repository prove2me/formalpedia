-- Prove2me | Theorems.hex_6e.hex_81.Thm_N4Code_class1_W3prime_w3_box
-- name    : N4Code.class1_W3prime_w3_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:37:02.609786+00:00
-- url     : https://prove2.me/theorems/6e81cd59-63c4-5796-9f01-b448aae03f3a
-- title:
--   N4 Code: class1 W3prime w3 box
-- statement:
--   Step 3 of `W5 ⊆ W3'`: the `w3` box bounds
--   `(|3|-|6|)/2 ≤ w3 ≤ (|3|+|6|)/2` (division-free), from `w3 ≤ |3|` and
--   `|3| ≤ |6|`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1061-L1064
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1061-L1064

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_W3prime_w3_box {n : ℕ} (C : Code n) (w3 : ℕ)
    (hle : count C 3 ≤ count C 6) (hw3le : w3 ≤ count C 3) :
    count C 3 ≤ 2 * w3 + count C 6 ∧ 2 * w3 ≤ count C 3 + count C 6 := by sorry
