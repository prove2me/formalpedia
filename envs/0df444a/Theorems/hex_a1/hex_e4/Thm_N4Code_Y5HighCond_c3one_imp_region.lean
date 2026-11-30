-- Prove2me | Theorems.hex_a1.hex_e4.Thm_N4Code_Y5HighCond_c3one_imp_region
-- name    : N4Code.Y5HighCond_c3one_imp_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:54:56.262597+00:00
-- url     : https://prove2.me/theorems/a1e48664-07e8-5990-b5a5-665f70b5a1f8
-- title:
--   N4 Code: Y5 High Cond c3one imp region
-- statement:
--   The high Y5 conditions force the eq:of2 region on (w1′, w6) with
--   w1′ = |1| − w1 + 1 (paper eq. 12 → eq. of2; direct algebra, no parity).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5578-L5598
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5578-L5598

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5HighCond_c3one_imp_region {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ)
    (hw1le : w1 ≤ count C 1) (hw6le : w6 ≤ count C 6)
    (hcond : Y5HighCondC3one C w1 w5 w6) :
    count C 6 + 1 ≤ 2 * w6 ∧
      2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6 := by sorry
