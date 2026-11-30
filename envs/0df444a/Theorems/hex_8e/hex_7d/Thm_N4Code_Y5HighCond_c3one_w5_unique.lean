-- Prove2me | Theorems.hex_8e.hex_7d.Thm_N4Code_Y5HighCond_c3one_w5_unique
-- name    : N4Code.Y5HighCond_c3one_w5_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:55:37.192962+00:00
-- url     : https://prove2.me/theorems/8e7d9fdc-99ad-4e3e-a879-e8a489bb76d5
-- title:
--   N4 Code: Y5 High Cond c3one w5 unique
-- statement:
--   The high Y5 equation determines w5 from (w1, w6).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5625-L5632
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5625-L5632

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5HighCond_c3one_w5_unique {n : ℕ} (C : Code n) {w1 w5 w5' w6 : ℕ}
    (h1 : Y5HighCondC3one C w1 w5 w6) (h2 : Y5HighCondC3one C w1 w5' w6) :
    w5 = w5' := by sorry
